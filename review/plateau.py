"""Independent exact check of the witness in the unnumbered corollary.
This is not a check of the unrestricted upper bound at 2."""
from itertools import product
from collections import Counter

scores = [sum(row) for row in product((-1, 1), repeat=8)]
# A positive score divided by sqrt(8) exceeds t iff its square exceeds 8*t^2.
def at(cut):
    return Counter((s*s > cut) - (s*s < cut) if s > 0 else -1 for s in scores)

left, right = at(8*4), at(8*9//2)
if left != {-1:247, 1:9} or right != {-1:247, 0:8, 1:1}:
    raise ValueError("endpoint counts")
if {s for s in scores if s > 0 and s*s > 32} != {6,8}:
    raise ValueError("smallest winning score")
print("Eight signs, 256 rows. At 2 there are 9 wins and 0 ties.")
print("At 3/sqrt(2) the counts are 1 win and 8 ties. Minimum winning score at 2 is 6/sqrt(8).")
