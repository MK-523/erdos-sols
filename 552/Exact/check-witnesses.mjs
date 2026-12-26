// Independent graph audit. The Lean proofs establish the universal upper bounds.
import {readFileSync} from "node:fs";

const check = (source, n, expected) => {
  // Read just the adjacency lists. No proof hints or bit masks are used.
  const block = source.split("def data" + n + " : List (List Nat) := ")[1].split("def bits")[0];
  const rows = JSON.parse(block.trim());
  const N = rows.length;
  if (N !== expected - 1) throw Error("order for " + n);
  const neighbors = rows.map(row => new Set(row));
  const pairs = new Uint8Array(N * N);
  const degrees = {};
  let total = 0, common = 0;
  rows.forEach((row, x) => {
    if (row.length !== neighbors[x].size || neighbors[x].has(x)) throw Error("loop or repeat");
    if (row.length < N - n) throw Error("blue star");
    for (const y of row) {
      if (!Number.isInteger(y) || y < 0 || y >= N || !neighbors[y].has(x)) throw Error("edge");
      for (const z of row) if (y < z) {
        if (pairs[y*N+z]++) throw Error("four-cycle through " + y + ", " + z);
        common++;
      }
    }
    degrees[row.length] = (degrees[row.length] || 0) + 1;
    total += row.length;
  });
  return {n, N, degrees, edges:total/2, common, disjoint:N*(N-1)/2-common};
};

for (const [n, expected] of [[83,93],[98,109],[102,113],[582,607],[584,609]]) {
  const source = readFileSync(new URL("./lean/W" + n + ".lean", import.meta.url), "utf8");
  console.log(JSON.stringify(check(source, n, expected)));
}
