/* 加密位置轉傳：最小 MQTT 用戶端（瀏覽器與 Node 共用）。轉傳站只看得到密文。 */
(function (root) {
  const HOSTS = ['wss://broker.emqx.io:8084/mqtt', 'wss://broker.hivemq.com:8884/mqtt'];
  const enc = new TextEncoder(), dec = new TextDecoder();
  const b64 = u => btoa(String.fromCharCode(...u)), un64 = s => Uint8Array.from(atob(s.replace(/-/g, '+').replace(/_/g, '/')), c => c.charCodeAt(0));
  const str = s => { const b = enc.encode(s); return [b.length >> 8, b.length & 255, ...b]; };
  const pkt = (h, body) => { let n = body.length, l = []; do { let d = n % 128; n = n >> 7; l.push(n ? d | 128 : d); } while (n); return new Uint8Array([h, ...l, ...body]); };
  async function setup(k) {
    const raw = un64(k), h = new Uint8Array(await crypto.subtle.digest('SHA-256', new Uint8Array([...enc.encode('topic:'), ...raw])));
    return { key: await crypto.subtle.importKey('raw', raw, 'AES-GCM', false, ['encrypt', 'decrypt']), topic: 'hsr/' + [...h.slice(0, 16)].map(x => x.toString(16).padStart(2, '0')).join('') };
  }
  function session(url, onOpen, onPkt, ms) {
    return new Promise((ok, no) => {
      const ws = new WebSocket(url, 'mqtt'); ws.binaryType = 'arraybuffer'; let buf = [];
      const end = (e, v) => { clearTimeout(t); try { ws.close(); } catch {} e ? no(e) : ok(v); };
      const t = setTimeout(() => end(new Error('timeout')), ms);
      ws.onerror = () => end(new Error('連不上')); ws.onclose = () => end(new Error('斷線'));
      ws.onopen = () => ws.send(pkt(0x10, [...str('MQTT'), 4, 2, 0, 30, ...str('h' + Math.random().toString(36).slice(2, 14))]));
      ws.onmessage = m => {
        buf.push(...new Uint8Array(m.data));
        for (;;) {
          let i = 1, n = 0, s = 0; if (buf.length < 2) return;
          for (;;) { if (i >= buf.length) return; const d = buf[i++]; n += (d & 127) << s; s += 7; if (!(d & 128)) break; }
          if (buf.length < i + n) return;
          const h = buf[0], b = buf.slice(i, i + n); buf = buf.slice(i + n);
          if (h >> 4 === 2) b[1] ? end(new Error('拒絕')) : onOpen(ws); else onPkt(h, b, end);
        }
      };
    });
  }
  /* QoS 1 + retained，等到轉傳站回覆收到才算成功 */
  let busy = Promise.resolve();
  function put(topic, msg) {
    const all = HOSTS.map(u => session(u, ws => ws.send(pkt(0x33, [...str(topic), 0, 1, ...msg])), (h, b, end) => { if (h >> 4 === 4) end(null, true); }, 9000));
    busy = Promise.allSettled(all); return all;
  }
  async function send(k, obj) {
    const { key, topic } = await setup(k), iv = crypto.getRandomValues(new Uint8Array(12));
    const c = new Uint8Array(await crypto.subtle.encrypt({ name: 'AES-GCM', iv }, key, enc.encode(JSON.stringify(obj))));
    const msg = enc.encode(b64(new Uint8Array([...iv, ...c])));
    return Promise.any(put(topic, msg));
  }
  /* 傳空白內容，讓兩個轉傳站都刪掉留著的位置 */
  async function clear(k) { const { topic } = await setup(k); await busy; return (await Promise.allSettled(put(topic, []))).every(r => r.status === 'fulfilled'); }
  async function read(k) {
    const { key, topic } = await setup(k);
    const one = u => session(u, ws => ws.send(pkt(0x82, [0, 1, ...str(topic), 0])), (h, b, end) => {
      if (h >> 4 !== 3) return; const n = (b[0] << 8) + b[1]; end(null, un64(dec.decode(new Uint8Array(b.slice(2 + n + (h & 6 ? 2 : 0))))));
    }, 6000);
    const got = [];
    for (const r of await Promise.allSettled(HOSTS.map(one))) if (r.value) try { got.push(JSON.parse(dec.decode(await crypto.subtle.decrypt({ name: 'AES-GCM', iv: r.value.slice(0, 12) }, key, r.value.slice(12))))); } catch {}
    return got.sort((a, b) => b.t - a.t)[0] || null;
  }
  root.Relay = { send, read, clear };
})(globalThis);
