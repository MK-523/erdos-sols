"""Run the numerical proofs for Erdős 1082. Python 3.10+, standard library.

The regular polygon, rich circle, valuation and cut arguments are separate.
This script verifies no external theorems and runs no proof assistant.
"""
from pathlib import Path
from fractions import Fraction as F
import subprocess
import sys

HERE=Path(__file__).resolve().parent
MAIN=("check_tail","check_finite","check_23","check_100","check_35",
      "check_shifted","check_3504","check_split","check_uniform_split","check_h8")
EARLIER=("check_projection","check_coverage","check_affine","check_3501","check_3503")
REPLAY=("replay","replay_shifted")

def arithmetic():
    # Bounds for the lower endpoint of t used in Integer, Affine and Diameter.
    C=F(352,1000)
    assert C*F(18,100)<F(252,1000)**2
    assert F(3,2)-1/(46*C)<F(144,100)
    assert F(18,100)<F(425,1000)**2 and F(15,1000)<F(123,1000)**2
    assert (F(27,100)+F(144,100)**2*C/5+F(225,10000)
            +F(123,1000)*F(425,1000)<F(1,2))
    # Upper t bounds on the finite ranges used by the main proof.
    for c,n0,n1,A,J,V,T in [(F(7,20),101,1000,F(2928,10000),F(28,100),2,8),
                           (F(219,625),137,1333,F(19,100),F(28,100),F(28,10),16)]:
        assert 3*c-1+F(1,n0)<=F(6,100)
        assert (2+16*c*F(7,4))*F(18,100)<3-A
        assert (2+48*c)*(9*c-3-F(6,n1))<=3-A
        # The product derivative is decreasing and positive at x=3.
        assert 16*c*(9*c-3-F(6,n1))-(2+48*c)*F(6,n1)>0
        assert (16*F(12,100))**2*c*F(6,100)<J**2
        assert A*V**2>J*V+F(18,100)*F(2624,1000) and 2*V**2<=T
    # For the final rounding, enumerate only up to the affine crossover.
    c=F(35064,100000)
    assert (c-F(349,996))*1343>F(8,25)
    for n in range(4,1343):
        k=1+int(max(F(219,625)*n,c*n-F(8,25)))
        assert 996*k>=349*n
    print("Auxiliary arithmetic passed.",flush=True)

def run(script):
    print("\nChecking",script,flush=True)
    subprocess.run([sys.executable,str(HERE/(script+".py"))],cwd=HERE,check=True)

if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Do not disable assertions.")
    if sys.argv[1:] not in ([],["--all"]):
        raise SystemExit("Usage: python3 verify.py [--all]")
    arithmetic()
    for name in MAIN:
        run(name)
    if sys.argv[1:]:
        for name in EARLIER+REPLAY:
            run(name)
    print("\nAll selected numerical checks passed.")
