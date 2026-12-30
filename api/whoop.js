/* Strong Plan: the small helper between his app and WHOOP. It keeps nothing and logs nothing. The newest login also stays on his phone in a cookie that only this helper can read, so closing the app halfway cannot lose it. It only talks to WHOOP. */
const W = process.env.WHOOP_BASE || "https://api.prod.whoop.com";
const PATHS = { rec: "/v2/recovery", cyc: "/v2/cycle", slp: "/v2/activity/sleep", wko: "/v2/activity/workout" };
async function token(form) {
  const r = await fetch(W + "/oauth/oauth2/token", { method: "POST", headers: { "Content-Type": "application/x-www-form-urlencoded" }, body: new URLSearchParams(form) });
  let j = {}; try { j = await r.json(); } catch (e) {}
  /* only a real "no" from WHOOP counts as logged out. Being busy or a broken answer does not */
  if (!r.ok || !j.access_token) return [r.status === 429 ? 429 : j.error && (r.status === 400 || r.status === 401) ? 401 : 502, { error: String(j.error || "login") }];
  return [200, { access: j.access_token, refresh: j.refresh_token || "", exp: j.expires_in || 3600 }];
}
async function list(path, tk, days) {
  const out = []; let next = "";
  for (let i = 0; i < 4; i++) {
    const q = new URLSearchParams({ limit: "25", start: new Date(Date.now() - days * 864e5).toISOString() }); if (next) q.set("nextToken", next);
    const r = await fetch(W + "/developer" + path + "?" + q, { headers: { Authorization: "Bearer " + tk } });
    if (!r.ok) { const e = new Error("whoop"); e.st = r.status; throw e; }
    const j = await r.json(); out.push(...(j.records || [])); next = j.next_token || ""; if (!next) break;
  }
  return out;
}
const CK = "sp_w", jar = (v, age) => CK + "=" + v + "; Path=/api; Max-Age=" + age + "; HttpOnly; Secure; SameSite=Strict";
/* the cookie belongs to one key: "client id|refresh code" */
function kept(req, id) {
  const m = /(?:^|;\s*)sp_w=([^;]+)/.exec(req.headers.cookie || ""); if (!m) return "";
  try { const v = decodeURIComponent(m[1]), i = v.indexOf("|"); return v.slice(0, i) === id ? v.slice(i + 1) : ""; } catch (e) { return ""; }
}
module.exports = async function (req, res) {
  res.setHeader("Cache-Control", "no-store");
  const end = (s, o) => { res.statusCode = s; res.setHeader("Content-Type", "application/json"); res.end(JSON.stringify(o)); };
  try {
    if (req.method !== "POST") return end(200, { ok: 1 });
    const o = req.headers.origin; if (o && new URL(o).host !== req.headers.host) return end(403, { error: "origin" });
    const b = typeof req.body === "string" ? JSON.parse(req.body) : req.body || {}, s = (v) => String(v || "").slice(0, 4000);
    const keep = (a) => { if (a[0] === 200 && a[1].refresh) res.setHeader("Set-Cookie", jar(encodeURIComponent(s(b.id) + "|" + a[1].refresh), 34e6)); return end(...a); };
    if (b.a === "bye") { res.setHeader("Set-Cookie", jar("", 0)); return end(200, { ok: 1 }); }
    if (b.a === "code") return keep(await token({ grant_type: "authorization_code", code: s(b.code), client_id: s(b.id), client_secret: s(b.secret), redirect_uri: s(b.back) }));
    if (b.a === "refresh") {
      /* the cookie is never older than what the app has, so it goes first */
      const c = kept(req, s(b.id)), L = [...new Set([c, s(b.refresh)])].filter(Boolean); let a = [401, { error: "login" }];
      for (const x of L) { a = await token({ grant_type: "refresh_token", refresh_token: x, client_id: s(b.id), client_secret: s(b.secret), scope: "offline" }); if (a[0] !== 401) break; }
      return keep(a);
    }
    if (b.a === "get") {
      const days = Math.max(1, Math.min(60, +b.days || 7)), k = Object.keys(PATHS), out = {}; let bad = 0;
      const r = await Promise.allSettled(k.map((x) => list(PATHS[x], s(b.access), days)));
      r.forEach((x, i) => { if (x.status === "fulfilled") out[k[i]] = x.value; else bad = bad === 401 ? 401 : x.reason.st || 502; });
      return bad && (bad === 401 || !Object.keys(out).length) ? end(bad, { error: "whoop" }) : end(200, out);
    }
    return end(400, { error: "ask" });
  } catch (e) { return end(502, { error: "helper" }); }
};
