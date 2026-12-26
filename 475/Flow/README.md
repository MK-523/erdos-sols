# An explicit density range for Erdős 475

For n distinct nonzero residues modulo a prime p, the arguments in this directory give an order with all partial sums distinct, including the initial zero except for a necessary final return to zero, provided
$$
 p\ge4.9n,\qquad \log n\ge 10^{60}.
$$
The logarithm is natural. The size condition is extremely large. This result leaves the general problem unresolved and does not replace bounds for smaller n.

The qualitative sufficiently-large-prime case for nonempty partial sums was already proved by [Pham and Sauermann with earlier work](https://arxiv.org/abs/2602.15797). [Kuang and Wang](https://arxiv.org/abs/2612.02209) treat sufficiently large sets in finite groups. The focus here is quantitative and includes the starting vertex. No priority claim is intended.

## Reading the proof

1. [Point probability](Erdos475-Adjacent-Swaps.md) supplies a concentration bound for sums of random fixed-size subsets. The relevant sections were extracted from a longer note.
2. [Local orders](Flow.md) reroutes paths in the lattice of subsets around forbidden vertices. A queue fills the gaps between sections.
3. [Combining intervals](Five.md) proves the intermediate bound $p\ge5n$ at a larger cutoff. The proof uses weighted comparisons of prescribed sets and controls bad degrees by sampling many witnesses.
4. [Improved cutoff and density](Cutoff.md) changes the gap procedure, reduces the size cutoff and adjusts the phase and overlap estimates. Section 6 supplies the final factor 4.9.

## Verification

Run `python3 -B Verify.py` with Python 3.10 or later. [The reference output](verify.log) includes the lower bound on coverage of the 245 phases and the upper bound used in the final probability estimate. The checks use fractions and integer square roots with decimals for display. They verify selected constants. The flow construction and its probabilistic analysis remain written arguments without complete formal verification or external peer review.
