"use strict";
// Run with node CheckJumps.js. No dependencies.
// All counts below are obtained directly from triples and the individual shifts.
function check(ok, label) {
  if (!ok) throw new Error(label);
}

function checkPrime(p, g) {
  const m = p - 1, n = p * m;
  const powers = [];
  let v = 1;
  for (let i = 0; i < m; i++) {
    powers.push(v);
    v = v * g % p;
  }
  check(v === 1 && new Set(powers).size === m, "generator");
  const A = [], mark = new Uint8Array(n);
  for (let x = 0; x < n; x++) {
    if (x % p === powers[x % m]) {
      A.push(x);
      mark[x] = 1;
    }
  }
  check(A.length === m, "CRT size");
  const diff = new Int32Array(n), U = new Int32Array(n);
  for (const x of A) for (const y of A) {
    if (x === y) continue;
    diff[(x - y + n) % n]++;
    for (const w of A) {
      if (w !== y) U[(x - y + w + n) % n]++;
    }
  }
  for (let z = 0; z < n; z++) {
    check(diff[z] === Number(z % m !== 0 && z % p !== 0), "differences");
    const formula = (m - 2) * (1 - mark[z]) + Number(z % p === 0);
    check(U[z] === formula, "triple formula");
  }
  let smaller = 0, larger = 0;
  for (let h = 1; h < n; h++) {
    const deltas = [];
    let jumps = 0;
    for (let z = 0; z < n; z++) {
      const d = U[(z + h) % n] - U[z];
      if (Math.abs(d) > 1) jumps++;
      deltas.push(d);
    }
    check(jumps === 2 * m - 2 * diff[h], "number of jumps");
    if (jumps === 2 * m) larger++;
    else smaller++;
    deltas.sort((a, b) => a - b);
    let lo = 0, hi = 0;
    for (let i = 0; i < m; i++) {
      lo += deltas[i];
      hi += deltas[n - 1 - i];
    }
    const predicted = (m - diff[h]) * (m - 2) + Number(h % p !== 0) + diff[h];
    check(Math.max(-lo, hi) === predicted, "maximum displacement");
  }
  check(smaller === m * (m - 1) && smaller + larger === n - 1, "shift totals");
  console.log("p=" + p + ", M=" + m + ", shifts=" + (n - 1) +
              ", 2M-2 jumps=" + smaller + ", 2M jumps=" + larger);
}

for (const [p, g] of [[5, 2], [7, 3], [11, 2], [13, 2], [17, 3], [19, 2],
                       [23, 5], [29, 2], [31, 3], [37, 2]]) {
  checkPrime(p, g);
}
