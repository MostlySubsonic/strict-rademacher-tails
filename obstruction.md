# A specific obstruction outside the perturbation regions

[Proven, computer-assisted] The five historical ratios retained in obstruction.py and the first-passage rule with the stated scalar tail prices are insufficient on their own to prove the universal claims by a single conditioning on m=k+4 signs. This remains true in conjunction with symmetry, unit variance, all Gaussian even moment upper bounds and the five one-sided lower bounds from Hollom and Portier. This concerns a relaxation. Neither law below is a Rademacher sum.

Give the m head signs coefficient 1/√11 and the remaining independent variable the form √((11−m)/11) Y. In each example Y is a fair sign times a positive magnitude. The following probabilities are for the magnitude.

* For k=3 put probability 0.6 at √(1489/3750) and 0.4 at 1.38.
* For k=4 put probability 0.75 at √(2833931/7500000), 0.1874 at 1.53, 0.04 at 1.70 and 0.0226 at 2.68.

[Computed] Exact mean squares equal one. The even moments through degree eight satisfy the Gaussian upper bounds and the largest squared magnitude is below nine, which proves the later bounds by induction. Both distributions have non-dyadic atom probabilities, impossible for a finite sum of independent uniform signs.

Let U(t) be the minimum of 1/2, 3.18 times the standard Gaussian upper tail, 1/4 for t≥1 and 1/8 for t≥√2. Use the last two bounds only on the indicated domains. The code obstruction.py checks all five historical ratios and all five Hollom–Portier breakpoints. For the decreasing upper price U it checks the left limit at every positive atom. These checks suffice on the entire nonnegative half-line.

It also checks the first-passage price at every 0≤r≤g, with variance one. Let G be the smallest positive atom strictly above g. If none exists the strict tail is zero. Let R be the largest positive atom strictly below r, using zero if none exists. Then

    P(Y>g) = P(Y≥G),       P(Y≥r) = P(Y>R).

The maximum admissible first-passage q is (g(g−r)−1)/(1+r²/4). Whenever positive, it increases in g and decreases in r. It is strictly smaller than the corresponding expression at G,R. The checker bounds this expression upwards by rounding the product GR down while keeping the squares exact. It checks P(Y≥G)/(2P(Y>R)) against the left limit of U at the resulting square root. This covers the entire continuum of comparisons with c=U(√q). Stronger scalar comparisons are outside this control.

Summing the strict sign rows explicitly gives the following totals, in units of one head row.

| k | Sum of conditional wins | Budget |
|---|---|---|
| 3 | 41/5 | 8 |
| 4 | 45039/5000 | 9 |

Thus even allowing the actual all-positive loss cannot close this relaxation. The heads match those of the eleven-equal example. The genuine eleven-equal sum has just 67 wins out of 2048 at either endpoint. The obstruction is replacing the remainder by an arbitrary law subject only to these constraints. Additional information, for example about the coefficient cap and characteristic function of the same remainder, would be needed to close the gap by this route.
