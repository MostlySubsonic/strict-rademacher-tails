# Independent checker specification

[Proven] The mathematical rules and notation are in paper/Strict-Tails-v2.2.tex. [Computed] The two exhaustive traversals below have no outstanding box. A reimplementation can choose different cuts, rounding, filters or lists of sufficient tests if it proves coverage and every accepted leaf. This specification gives the actual choices to reproduce the supplied totals. No stored cut sequence is trusted.

## 1. Probabilities and rounding

All wins are strict. For a shorter list use the minimum price $U$ of Section 1. Round the normal argument down to a multiple of .001, clamping to 10 from above, and round $1.59\,\mathrm{erfc}(z/\sqrt2)$ up to a multiple of $10^{-9}$. Test the rational squared breakpoints separately before rounding the argument. Use one for a negative threshold, even if the variance vanishes. At nonnegative threshold with zero variance use zero. At a loss the event is inclusive. Never substitute a smaller bound that counts a tie as a win.

Use outward enclosures throughout. The interval generator sets 160 bits, or 224 on the second run. It checks the normal constant, exponential bounds, leading gap and interpolation constant. Every assertion uses an exception or a failing process. The only machine square root in the proof code proposes an integer, then inequalities on its square and its successor certify the result. The floating point LPs that found some polynomials are absent.

## 2. Singleton coordinates

Scale coordinates by $M=262144$. Begin with one interval $[0,64M]$ repeated $k+4$ times in increasing order. On each box use the two pair bounds, intrinsic pair floor, all larger layers and five loss levels from Section 4. In the first pair bound compute the square root after removing the two selected lower squares. Floor each square root and floor the subsequent division by two. For larger layers first floor the lower bound on $d$ and then multiply by $j-1$.

Try the summed prices, intersecting pairs, appended signs and passage in that order. For appended signs sort pairs lexicographically by (lower threshold, price), take the first two and try the others in order. Skip prices above 1/16 and stop below 1/20. Require $0<t<a$ and apply the displayed square test with $4M^2$ for the scaled variance term. Subtract just the first loss and three selected prices from the original direct comparison. For passage try each successive upper endpoint $t$ with $t$ at most every lower gain $g$. Charge $\min(1,2U(\sqrt q))$ with $q=4\max(0,g(g-t)-M^2)/(4M^2+t^2)$. Compare the sum with the number of upper endpoints through this position. At zero $q$ the unit price follows by containment.

If no test succeeds, take the first maximum of $(r-l)/(M+l)$, split the entire repeated bin at the floored midpoint and try every lower-bin count from zero through its multiplicity. Failure at depth 32 or an unsplittable interval rejects. No data from the second traversal enter this one.

## 3. Boxes of coefficients

Use integer units $1/1000$ for magnitudes and $1/A$ for variances and thresholds, $A=10^6$. Write $D=1000$, $F=10^9$ for the probability and log multiplier, $t_0=\lfloor A\sqrt k\rfloor$ and $e=73000$. The variable C in C++ is $2FC_k$. Start with $b=160,125,125$ respectively. Visit each $n=0,\ldots,\lfloor A/b^2\rfloor$ with $n$ copies of $[b,1000]$ in decreasing order and variance interval $[0,A]$. A tail of any finite length with cap $b$ remains. Expand into lower and upper endpoints $l_i,r_i$. Intersect $[v,u]$ with $[A-\sum r_i^2,A-\sum l_i^2]$ at every node. Reject the box as infeasible if empty or if $D\sum_{i\le k}l_i>t_0-e$ or $D\sum_{i\le k+1}l_i>t_0$. Unmarked lower endpoints are zero.

In order try the $k$ head, the $k+3$ head, the forbidden singleton, the spectral test and the full marked head. For each successful leaf stop. Otherwise choose a split as follows.

* For each bin of width $w>1$ and multiplicity $m$ take $Z=w^4m$. Choose the first maximum or use $Z=0$ if none.
* In order try 50000, 12500, 3200, 800, 200, 50, 12, 7000, 22000, 1600, 4500, 9500, 35000. Use the first $p$ with $v<p<u$ and $100Z<ap^2$, where $a=9$ for multiples of 1000 other than 50000 and $6400$ otherwise. Visit both closed parts.
* Otherwise take the chosen bin. Cut $[b,1000]$ at 352, $[b,352]$ at 226, others at the floored midpoint. Visit every upper-bin count from zero through $m$ and preserve order. Both bins include the cut. No cut, depth 96, or ten million nodes in a root aborts. Check the edge count equals nodes minus one in each root.

## 4. Conditional leaves

For a marked prefix of length $h$ bound its residual variance below and above by
$$
 V=v+\sum_{i>h}l_i^2,\qquad
 U_*=\min(A-\sum_{i\le h}l_i^2,u+\sum_{i>h}r_i^2).
$$
In this section indices are one-based and sums after $h$ end at $n$. For a row with flipped lower sum $x$, flipped lower square sum $s$, and positive set $J$, bound its threshold from below by $Dx+t_0$ minus the smaller of $D\sum_J r_i$ and $1+\lfloor D\sqrt{|J|(A-V-s)}\rfloor$. If at most $k$ positives, the threshold is at least $Dx+e$. If at least $k+1$, it is at least $Dx$ minus $D$ times the sum of positive upper endpoints after the first $k+1$ positives. For a nonnegative threshold bound $t$ at variance upper bound $U_*>0$, the squared argument is $t^2/(AU_*)$. Clip $t$ to $10^7$ from above before pricing. When using the central bound at $t>0$, charge
$$
 F/2-\left\lfloor\frac{(F/2)t}{1+\lfloor\sqrt{t^2+8D^2 U_*}\rfloor}\right\rfloor.
$$

* At $h=k$ take $U_*=A-\sum_{i\le k}l_i^2$ and $t=\max(e,t_0-D\sum_{i\le k}r_i,Dl_{k+1})$. Use the central charge on the empty row and the scalar charge at $t+2Dx$ on the others.
* At $h=k+3$ require $U_*\le240000$. Charge one for the empty row. For the first $h-2$ singletons use the endpoint and Cauchy bounds, zero, $D(l_i-r_h)$, and for the first also $t_0-(h-2)(1+\lfloor D\sqrt{(A-V)/h}\rfloor)$. Improve the scalar price by the central charge if the threshold bound dominates $D$ times the next upper endpoint (or cap) or its square is at least $AU_*$. Also permit the first singleton for $k>2$ by the actual cap implication in Section 6. Use the joint charge below for the last two. Price multiple flips by the general rules above. Require the total at most $(h+2)/2$, which is no larger than the budget.

  **Last two singletons.** The last threshold is the smaller. Its integer lower bound $L$ and the joint charge in units of $1/F$ are
  $$
  L=t_0-D\left(\sum_{i=1}^{h-1} r_i-l_h\right),\qquad
  J=\begin{cases}
  F & L<0,\\
  2\,\mathrm{price1}(L,U_*) & L\ge0.
  \end{cases}
  $$
  Here $\mathrm{price1}$ is the integer scalar price from §1. Do not clamp $L$ to zero before choosing the branch. The actual thresholds sum to $2(T-S_{k+1})>0$ by stopping. By symmetry, reflect the remainder for one of them. The two strict events are now disjoint, establishing the first branch at every variance. In the second branch both thresholds are at least $L/A$. At $U_*=0$ the charge is zero for $L=0$ as well as for $L>0$. With $U_*>0$ each scalar price is at most $F/2$. See State::lastTwo and review/charge.cpp.

* For $k>2$ and $n\ge k+4$ discard if $D(\sum_{i=2}^{k+4} l_i-r_1)>t_0$.
* For $h=n$ require $k\le n\le14$ and $u\le260000$. Include the clipped quadratic bound of Section 6 with $z=l_i+r_i$ in coefficient units, $B_0=A-V-s$. Round its result times $D$ up before subtraction. For $k>2,h=k+4$ use zero as an extra threshold lower bound for flipping only position one. Keep the first two positions separate, keep all separate at six, and group other identical intervals by flip count with binomial multiplicities.
* Sum scalar charges. The partition bound in article §6 requires integers $f\ge0$, $j\ge1$, $p\ge2$ with $h=f+pj$. The equal weights $1/p$ then satisfy Lemma 7. The two-row test below also allows disjoint sets with up to $k+1$ common positive positions. The general loop takes only $p\ge3$. Scan fixed count $f=0,1,2$, then flip count $j=1,2,3$ within each $f$. At $f=0$ if no layer selected and $0\le h-2j\le k+1$, select the cap $\binom hj/2$. Also test $p=(h-f)/j$ integral, $p\ge3$ and $fp+j(p-2)^2\le kp$. Select this partition if no layer selected or $j$ strictly improves the selected flip count. Cap the selected layer outside the fixed first positions at $\binom{h-f}j(p-1)/p$, rounded up. Only the last selected cap is applied. At $k=2,h=6$ separately try from the original sum pairing two-flip masks in decreasing cost order with the most costly unused disjoint singleton. Break ties by smaller mask, with the first position the low bit. Cap each paired sum at one.
* Independently try the staircase of Section 6. Start with twice the number of negative thresholds. Sort events $(|t|,\pm\text{multiplicity})$, with decreases before increases. A new record above the previous maximum adds twice the record increment times the scalar charge at $|t|$. Compare the result with twice the budget. At a shared knot the strict count is no higher than either side. No layer or singleton saving is applied to this test.

## 5. Projection inputs

[Computed] The counts of passing directions are 1, 38 and 33. A tuple $(g,f,u,H)$ specifies $g$ threes, $f$ twos and $u$ ones in that order, then the high-row cutoff. Convolve each sign from mass one at zero. Always check the high-row estimate and (5) of article §5. These imply $\|a-u_{\rm ref}\|_2^2>1/D_{\rm ref}$ for a putative shortest violation, with $u_{\rm ref}=d/\sqrt q$ padded by zeros. Here $D_{\rm ref}$ denotes the direction denominator, distinct from the coordinate multiplier $D$ of §3. This supplies the distance premise of Lemma 8. Angular containment alone does not justify the product bound. Use the smallest passing integer denominator from 1 to 160. For special directions a missing denominator aborts. All other directions may be omitted.

* At $k=2$ use $(0,0,8,2)$.
* At $k=3$ use $(0,0,7,3),(0,0,12,4),(0,1,8,4),(2,0,9,7),(0,6,3,7),(1,1,14,7),(1,3,6,7),(0,0,17,5)$.
* At $k=4$ use $(0,0,8,4)$ and $(0,f,q-4f,H)$ for $f=0,1,2$ and $(q,H)=(16,6),(21,7)$.
* Additionally for $k>2$ try $(0,f,q-4f)$ with $9\le q\le25$, $0\le f\le3$, $q-3f\ge9$ excluding earlier triples. Try each attainable $0\le H<\sqrt{kq}$ with no saving. Take the smallest passing denominator across cutoffs.

For the special directions use these savings, with direct checks of every hypothesis. For uniform $k+4$ when $k>2$ flip the first position. At $(0,6,3,7)$ flip positions one and eight. Check high score and all prefix inequalities and save one half. For $q=4k$ split units equally into four groups, flipping one group at a time. At $(2,0,9,7)$ split units into three groups, at $(1,3,6,7)$ into two. Apply the orbit formula. Use no saving on $(1,1,14,7)$.

For uniform 17 at $k=3$ or $q=21$ at $k=4$ use weights proportional to $(2,2,1,1,1)$. Each of the first two rows flips a disjoint block of $(3g+2f+u-H-2)/2$ units. From remaining units assign to pairs of rows $(3,4),(3,5),(4,5)$ respectively the counts $(3,1,1)$ at $f=2$, $(3,3,3)$ at $u=21$, or $(2,2,2)$ otherwise. All three rows flip all leftover units. At $f=2$ row five also flips one double. Compute orbit sizes as products of three binomial coefficients. Where the norm test fails for two equal weights, require at most $k+1$ common pluses. No combination of overlapping savings is used.

Use angles $z=h\pi/100$ for $h=55,57,\ldots,77$. At each $j$ try the least such $h$ with every interval satisfying
$$
 5P\sqrt k(100d_i-h)\le j l_i\le j r_i\le 5P\sqrt k(100d_i+h).
$$
Require the reference length at most $n$, and include the entire tail with $d_i=0$ and cap $\min(b,1+\lfloor\sqrt u\rfloor)$. The primary checker uses only extreme endpoints of each block, with upward left and downward right integer cutoffs. It may skip a direction when both signed upper bounds are below .005. Take each applicable upper exponential from Section 5 rounded up in units $1/F$.

## 6. Spectral arithmetic

The Gaussian comparison is $B(z)=3.18\,\overline\Phi(z)$ in the article. Write the trigonometric polynomial as $P_c(\theta)$. Each line of cosK.txt contains 46 signed integers $v_j$ in units $10^{-6}$. Use $p_j=1000v_j$. For $i=0,\ldots,6000$ form a lower integer sum $S_i$ of $p_j$ times enclosures for $10^7\cos(\pi ij/6000)$, reducing the numerator modulo 12000. Round cosine down for positive weights and up for negative weights. In units $1/F$ set the constant term to
$$
 \max\left(0,\max_i\{F\,1_{i\ge12000/P}+
 \operatorname{trunc}((9999999-S_i)/10^7)\}\right)
 +\left\lceil987\sum j^2|p_j|/28800000000\right\rceil .
$$
Truncation toward zero here is at least the required ceiling of $-S_i/10^7$. The nonnegative maximum and chord allowance apply throughout the period. Let this integer be $c$. For the upper bound $U_j$ on the product with the sign of $v_j$ folded in, scaled by $F$, accept if
$$
 (c+1-2FC_k)10^6+\sum |v_j|U_j\le0 .
$$
Try polynomials in file order. Charge one billionth for the remote error, also at $k=2$.

Put $t=2\pi j/(1000P\sqrt k)$. For $s$ in the following list take the integer slope $\lambda=\lfloor Ft^2s/1000\rfloor$.

    -850 -620 -550 -520 -505 -500 -470 -360 -260 -180 -130 -90 -60 -40 -25 -15
    -8 -4 0 4 8 15 25 40 60 90 130 200 300 500 1000

For each unit cell $[x,x+1]$ from 95 to 1000 check the cosine signs at both endpoints. Its angular width is below .04. With matching nonzero signs floor both endpoint log magnitudes times $F$. At $y=t(x+1/2)$ form the tangent $F\log|\cos y|-F\tan(y)(z^2-y^2)/(2y)$, rounded up at the two endpoint angles $z$. With a crossing or exact zero use both signs and upper value $\lceil F\log t\rceil$. Exact zero at an integer endpoint is possible only at $k=4$ and $jx=2500\bmod5000$. A missing lower bound is never used for an ambiguous sign. Subtract $\lambda x^2$ at each corresponding coordinate endpoint, using $x+1$ at the right endpoint. Over the cells of a bin take the largest adjusted upper value per possible sign and smallest lower value.

For each slope sum the larger signed upper log of each marked factor and record its sign parity. The other parity costs the cheapest available sign switch as proved in Section 5. Repeat with multiplicities. For residual cap $c_*=\min(b,1+\lfloor\sqrt u\rfloor)$, $z=tc_*$, variance endpoint $w=v,u$, add $\lambda(A-w)$ and the tail price. The unrestricted tail uses only the scalar cosine inequality from the proof of Lemma 8. No distance hypothesis is needed for this step. The upper tail log price is zero past $\pi$. Otherwise take the larger of
$$
 \left\lceil \lceil F\log|\cos z|\rceil w/c_*^2\right\rceil,\quad
 \left\lceil\lceil-FAt^2/2\rceil w/A\right\rceil.
$$
At an exact zero use $-10F$ for the inner first term. A nonpositive sign is allowed when $z\ge\pi/2$, so in that case either parity uses the larger head bound. Otherwise the lower log price is $\lfloor\lfloor F\log|\cos z|\rfloor w/c_*^2\rfloor$. Take the worst variance endpoint for each bound. Optimize the bounds over the 31 slopes. Use the negative of the lower magnitude only for an impossible opposite sign.

For exponentiation cap log inputs above at zero. Below or at $-32F$ use the interval $[0,1]$ in output units. Otherwise convert minus the log to millionths, flooring for an upper bound and ceiling for a lower bound. For integer $m$ in these units multiply directed tabulations of $\exp(-\lfloor m/1000\rfloor/1000)$ and $\exp(-(m\bmod1000)/10^6)$, rounding outwards after multiplication in units $1/F$.

## 7. Range and audit

* No more than 64 marked positions, 14 enumerated signs, eight singleton coordinates, or 46 harmonics are used. Endpoint sums of squares fit signed 32 bits. Integer square roots are verified on arguments from zero through $10^{18}$. For grouped rows the quadratic array uses $4(A-V)$ plus at most 14 terms bounded by $8\cdot10^6$ each. Conditional counts and costs fit signed 64 bits even after doubling.
* The generator and loader check $|p_j|\le100F$, $\sum|p_j|<500F$ and $0\le c<500F$. Mesh sums use signed 128 bits. The curvature numerator is below $1.05\cdot10^{18}$. The final scaled dot product fits signed 64 bits, with absolute sum below $1.01\cdot10^{18}$. Log entries are bounded by $1000F$, tail table values by $100F$, slopes by two million. Per factor adjusted extrema have magnitude at most $3000F$. Genuine sums are below $10^{15}$ in magnitude, separated from the $10^{17}$ missing-sign tag. Tail rate products before division are at most $10^{18}$. Exponential table products are bounded by $(F+1)^2$. The alternate convolution clamps impossible states below and distinguishes them at half the tag.
* The independent signed calculation recomputes interval extrema, combines each factor by the two-state maximum recurrence, tests all angle constraints coordinate by coordinate by squaring, and sums in signed 128 bits. It checks its upper bound for every nonzero term of every winning polynomial against the primary upper bound and verifies the inequality separately. It shares generated constants, splits, polynomial construction, exponent conversion and nonspectral code. This tests a specific source of risk. It is not an independent reimplementation of the entire theorem.
* Each first line per endpoint in expected.log lists $k$, roots, nodes, maximum depth, infeasible, leading $k$, leading $k+3$, forbidden singleton, spectral, summed rows, staircase, variance splits and bin splits. The second line gives polynomial uses. The verifier has to prove closure before comparing these regression totals. The singleton traversal checks its own totals. There is no stored positive bit for a box.

