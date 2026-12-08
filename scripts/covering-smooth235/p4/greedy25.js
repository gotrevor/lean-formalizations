// Is there a covering of Z with distinct moduli 2^a q^c > 1 (q odd prime)?  Randomized greedy on Z/(2^A q^C).
'use strict';
const q = +process.argv[2] || 5, A = +process.argv[3] || 6, C = +process.argv[4] || 2, TRIES = +process.argv[5] || 200;
const L = 2 ** A * q ** C;
const mods = []; for (let a = 0; a <= A; a++) for (let c = 0; c <= C; c++) if (a + c > 0) mods.push(2 ** a * q ** c);
let s = 7; const rnd = () => (s = (s * 1103515245 + 12345) % 2147483648) / 2147483648;
let best = L;
for (let t = 0; t < TRIES; t++) {
  const cov = new Uint8Array(L);
  const order = mods.slice().sort((x, y) => x - y + (rnd() - 0.5) * 0.0); // increasing
  const sol = [];
  for (const m of order) {
    const gain = new Int32Array(m);
    for (let x = 0; x < L; x++) if (!cov[x]) gain[x % m]++;
    let mx = -1; for (let r = 0; r < m; r++) if (gain[r] > mx) mx = gain[r];
    const cands = []; for (let r = 0; r < m; r++) if (gain[r] >= mx * (t === 0 ? 1 : 0.9)) cands.push(r);
    const r = cands[Math.floor(rnd() * cands.length)];
    sol.push([r, m]); for (let x = r; x < L; x += m) cov[x] = 1;
  }
  let unc = 0; for (let x = 0; x < L; x++) if (!cov[x]) unc++;
  if (unc < best) { best = unc; console.log('try', t, 'uncovered', unc, '/', L); if (unc === 0) { console.log(JSON.stringify(sol)); break; } }
}
