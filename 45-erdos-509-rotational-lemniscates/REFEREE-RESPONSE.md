# Erdős #509: response to the four analytic questions

**Leo Gao · AI-assisted research**

The [16 December 2026 review](https://erdosproblemaday.com/submission/mswnvc) marked
[9b22115](https://github.com/Leo66Gao/solved-conjectures/tree/9b2211574bde9838a218c26099c78cbfcc7dbfa3/45-erdos-509-rotational-lemniscates)
**unverified, not refuted**. It identified four points it had not checked. The numerical tests in the review are not assumptions or evidence needed by the proof below.

**What changed.** The subsequent [b2f1419 snapshot](https://github.com/Leo66Gao/solved-conjectures/tree/b2f1419b7036e79144db99035cd86bc44616c4c9/45-erdos-509-rotational-lemniscates/lean)
still needed a proof of `PolynomialAnalysis`. The new [Lean endpoint](lean/Erdos509.lean#L15-L60) instead proves `energyComparison_verified` and `bodySplit_verified`, then the unconditional `Split509.erdos_509_finite` and `Erdos509.erdos_509`. The axiom reports for both endpoints list only `propext`, `Classical.choice` and `Quot.sound`. This is a different proof of the [polynomial problem](https://www.erdosproblems.com/509). It does **not** certify every intermediate assertion in the old manuscript or the proposed splitting lemma for general analytic Jordan domains.

Here are the replacements, with pointers to the declarations that carry the argument. Names without a prefix are relative to `Split509`; `Chart` and `Weak` are its subnamespaces. The numbered equations mentioned below refer to the [earlier revised manuscript](https://github.com/Leo66Gao/solved-conjectures/blob/b2f1419b7036e79144db99035cd86bc44616c4c9/45-erdos-509-rotational-lemniscates/capacity-split.pdf).

## 1. Why the star-function argument works

Write $g$ for the centered, normalized polynomial Green function, $G$ for the Green function of $[-2,2]$, and $W(x)=\int_{\mathbb R}(g-G)(x,y)\,dy$. The proof uses the polynomial directly. In the normalized coordinates the next-to-leading coefficient is zero and the leading coefficient has the prescribed modulus. In particular [`Balanced.decay`](lean/Centered.lean) gives

$$
 |g(x,y)-G(x,y)|\le \frac{B}{1+x^2+y^2}.
$$

Thus $W$ exists, is continuous and vanishes at both infinities ([`Balanced.W_cont` and `Balanced.W_zero`](lean/StarTail.lean)). No subtraction of two infinite logarithmic integrals is used.

* **Which sets are moved?** For $t>0$, minimize the integral of $g(x,\cdot)$ over sets of length $2t$. [`star_optimal`](lean/StarOptimal.lean) uses a threshold for the squared polynomial modulus on the vertical line. It produces a compact optimizer containing $[a-d,a+d]$ with $d>0$, even when the Green function has a zero plateau. The [envelope argument](lean/StarEnvelope.lean) gives continuity of the resulting $W^*$.
* **How small must the circle be?** Given any $\delta>0$, choose $0<\rho<\min(\delta,d,t)$. With $e=\rho\sin\theta$ for $0\le\theta\le\pi$, [`stretch_length`](lean/Stretch.lean) and [`angle_bound`](lean/Rearrangement.lean) give admissible competitors of lengths $2(t+e)$ and $2(t-e)$ and the paired integral bound. There is no assertion about rearranging arbitrary sets at arbitrary radii. The same chosen center $a$ works for all these angles.
* **Why is Fubini valid?** The integrand in [`Balanced.drift_int`](lean/StarMean.lean) is the translated difference $g-G$ plus two terms restricted to compact vertical sets. The first is integrable uniformly over the angular variable by the decay estimate; the others are locally bounded on the relevant compact sets. Pairing opposite angles, using the submean for $g$ and the mean for $G$ away from the reference interval, proves `Balanced.star_mean`. The [rectangle argument](lean/Star.lean) needs only arbitrarily small admissible circles: adding a small multiple of $t+2t^2-X^2$ raises the circle average relative to the center by a strictly positive amount.
* **Where is the cut?** If the enclosing disk fails, a rotation places a point to the right of $2$. [Projected means](lean/Projected.lean) and [chord bounds](lean/Chord.lean) then give a positive value of $W$. Its decay gives a maximum; `Balanced.exclude_right` and reflection exclude both endpoints and the exterior. [`normalized_split`](lean/Normalized.lean) constructs `StarInput` for **both** orientations, at $p$ and $-p$ with $-2<p<2$. The [gap and hinge bounds](lean/Vertical.lean) exclude the entire line from the body and imply

$$
 H(x,s):=\int_{\mathbb R}\bigl(\max(g(x,y),s)-\max(G(x,y),s)\bigr)\,dy-W(p)\le0.
$$

The equality between this expression and the [formal definition](lean/WeakGreen.lean) is [`Balanced.clipped_exact`](lean/HDuality.lean). This sign is the input for the energy comparison.

## 2. What happens to the jump in the convex remainder?

The proof keeps the interface term, but avoids reconstructing the one-dimensional remainder $J$ from its improper integral in (10). For the two branches of the actual transplant $F$ set
$A=F_x^2,\ L=2F_xF_s,\ M=F_s^2$. The relevant weak action on a test $\varphi$ is

$$
 \mathcal T(\varphi)=\int_{s\ge0}
 \bigl(A\varphi_{ss}-L\varphi_{xs}+M\varphi_{xx}\bigr)\,dx\,ds.
$$

Here $U$ is the Green function of $[-2,p]$ and $b(x)=G(x,0)$. The [smooth density](lean/RegDensity.lean) is $2(F_{xs}^2-F_{xx}F_{ss})$. On the upper branch harmonicity of $F(x,G)=U$ and $G$ turns it into $2((F_{xs}+G_xF_{ss})^2+G_y^2F_{ss}^2)$. On the lower branch $F_{ss}=0$. Both densities are nonnegative.

For $s=b(x)>0$ take brackets to mean **upper minus lower**. The first tangential derivative agrees on the two sides. Differentiating the common trace a second time gives $f_0''=b''F_s^+$ because the upper Hessian along the tangent vanishes. In the boundary functional the coefficient of the derivative of the test cancels, and the remaining coefficient is

$$
 -2 f_0''[F_s]+b''[F_s^2]=-b''[F_s]^2\ge0.
$$

[`Chart.crease_traces`, `Chart.jump` and `Chart.singular_nonneg`](lean/RegCrease.lean) check this calculation for the actual branches. In particular $[F_s^2]$ in the middle expression is **not** $[F_s]^2$.

For integration, the proof straightens the interfaces by $x=2u\cosh s$. The flux is adjusted by a [divergence-free term](lean/RegFlux.lean). [`Chart.grid_jump`](lean/RegMoving.lean) gives the signed normal difference $-x[F_x]^2\varphi$ at $u=\pm1$. The left and right boundaries carry opposite orientations, so both contributions to the integral are nonnegative. One can check the correspondence directly: along either curve $x=x(s)$, $b'x'=1$, $b''= -x/(x')^3$ and $[F_s]=-x'[F_x]$, hence $-b''[F_s]^2|x'|=|x|[F_x]^2$. These are two descriptions of **one** interface contribution, not two terms to be added.

[`Chart.positive`](lean/RegPositive.lean) concludes $\mathcal T(\varphi)\ge0$ for nonnegative compactly supported $C^2$ tests avoiding $(p,0)$ and satisfying $\varphi_s(x,0)=0$. The [bottom traces](lean/RegBottom.lean) and [cell integrability](lean/RegGrid.lean) are part of this proof. Avoiding the pole at this step is essential.

## 3. Why no term is lost at the split point

The one-dimensional integration by parts in (12) is replaced by a compact test identity. For smooth compactly supported coefficients $a,\ell,m$ with $a_s(x,0)=\ell(x,0)=0$, put

$$
 P_h=a(x,h)+\ell(x,h)h_x+m(x,h)|\nabla h|^2,\qquad
 C=a_{ss}-\ell_{xs}+m_{xx}.
$$

[`Weak.TensorTest.duality`](lean/WeakDuality.lean) proves

$$
 \int_{\mathbb C}P_g-\int_{\mathbb C}P_G
     =\int_{s\ge0} H C\,dx\,ds.
$$

To see the cancellation, let $I$ be integration from $0$ to $s$. [`Weak.TensorTest.balance`](lean/WeakTensor.lean) replaces the left side with the graph difference for $R=a-I\ell_x+I^2m_{xx}$. Here $R_{ss}=C$ and $R_s(x,0)=0$. [Vertical integration](lean/HDuality.lean) gives $(H+W(p))C$ under the integral. The [zero-integral identity](lean/WeakCurl.lean) for $C$ removes the constant exactly. No second distributional derivative of the old $D$ at $p$ is assumed.

There is still a potential error when compact tests are extended to the pole. Write $\rho=\|(x,s)-(p,0)\|_\infty$. [`Balanced.quadratic`](lean/Quadratic.lean) bounds $d=W(p)-W(x)$ by $O(|x-p|^2)$ and its derivative, where defined, by $O(|x-p|)$. The [open strip](lean/GapStripe.lean) around the cut, [quadratic bound for $H$](lean/HQuad.lean), and [local Lipschitz bound](lean/HLip.lean) show that on a ball of radius $r$ the weight is $O(r^2)$ with Lipschitz constant $O(r)$. The [three tensor coefficients](lean/RegPole.lean) are $O(1/\rho)$ above the axis. On $1/S\le\rho\le2/S$, smooth the even extension of $H$ at radius less than $1/S$. The smoothed weight and its first derivatives are [bounded by](lean/WeakTiny.lean) $O(S^{-2})$ and $O(S^{-1})$. The cutoff derivatives cost $O(S)$ and $O(S^2)$, so the [product-rule error](lean/WeakTinyError.lean) is $O(S)$ on area $O(S^{-2})$. Its integral tends to zero. This argument controls the puncture rather than deleting it as a null set.

## 4. Regularity, weak integration and the limit at infinity

**Local regularity and boundary tests.** [`Balanced.trial_local`](lean/LocalEnergy.lean) proves local Lipschitz continuity of $v(z)=F(\Re z,g(z))$ by gluing the two extensions. The gap prevents the polynomial graph from encountering $(p,0)$. For the reference graph the argument uses [local square integrability](lean/RefEnergy.lean), not Lipschitz regularity at slit endpoints. [Weak harmonicity](lean/WeakHarmonic.lean) is used first inside the positive region. [Vertical masks](lean/WeakMask.lean) make the relevant primitives flat near value zero, then dominated convergence removes the masks. The [vertical cutoff](lean/FluxVertical.lean) is removed on integrable differences. Thus harmonicity across a level boundary, including a critical boundary point, is never presumed.

**The order of limits.** Take a smooth cutoff $\chi$ as in [`Weak.exists_exhaust`](lean/CurtainExhaust.lean). Extend the cut coefficients evenly, oddly, evenly in $s$, respectively, then mollify. [`Weak.Raw.adjoint`](lean/WeakAdjoint.lean) transfers the smoothing to the weight. Its mollification $\Phi$ is even and nonpositive. The test $-\chi\Phi$ satisfies the hypotheses in part 2, so $\mathcal T(\chi\Phi)\le0$. Expanding both derivatives leaves only the terms where a derivative hits $\chi$ as an upper error. For fixed $\chi$ the [almost-everywhere pullback identities](lean/FluxPull.lean) and [dominated graph limit](lean/GraphPull.lean) recover the actual cut energies. This is where the exceptional lines and positive-level seams are excluded almost everywhere; the distributional crease was already included in part 2.

**The two outer layers.** Put $R=K e^S$ with $K$ sufficiently large. On $R\le |x|\le2R$, $0\le s\le S+1$, [the weight is constant on the smoothing window](lean/FluxPhi.lean), so its smoothed derivatives vanish. On $|x|\le R$, $S\le s\le S+1$, those derivatives are uniformly bounded by [`Balanced.H_tail_lip2`](lean/FluxRadius.lean). Together with the [branch estimates](lean/RegLayers.lean), the [two error bounds](lean/RegError.lean) are $O(R^{-2})$ and $O((e^S S)^{-1})$, respectively. For a common constant $B$, [`Weak.error_majorant`](lean/FluxBoxes.lean) bounds the three box integrals together by $100B(1+K)/S$, uniformly for mollification radii below $1/S$. [`Weak.finite_comparison`](lean/WeakConclusion.lean) therefore bounds the cut energy difference by a constant times $1/S$.

Finally put $T=|\nabla v|^2$ and $U_0=|\nabla U|^2$. It would be invalid to pass separately to the two whole-plane integrals. The [tail estimate](lean/FluxUpper.lean) gives $|T-U_0|=O(|z|^{-3})$ off the null seam. With $\chi_h=\chi(\Re z,h(z))$ one has

$$
 |\chi_g T-\chi_G U_0|\le |T-U_0|+
        \frac{C}{1+|z|^2}U_0.
$$

[`Weak.physical_limit`](lean/FluxLimit.lean) proves integrability of the majorant and convergence after subtraction. Removing the cutoff **after** the mollifier gives [`Balanced.energy_nonpos`](lean/WeakConclusion.lean), namely $\int_{\mathbb C}(T-U_0)\le0$.

## From the comparison to the requested disks

The reference energy has asymptotic $2\pi(\log R-\log((p+2)/4))+o(1)$ by [the slit computation](lean/SlitFlux.lean). The proof does not introduce an unproved Green function for a cut piece. The [finite Gram estimate](lean/Gram.lean) for annular logarithmic fields and the [greedy-point lower estimate](lean/Fekete.lean) yield [`cap_upper_local`](lean/LocalTransfer.lean) with the Chebyshev definition of capacity. For a whole monic degree-$n$ body $\{|q|\le r^n\}$, the two orientations give bounds $r(p+2)/4$ and $r(2-p)/4$ for the two sides, summing to $r$. [`split_of_energy`](lean/DiskAssembly.lean) assembles the alternative.

[Transfer](lean/Transfer.lean) passes from whole polynomial bodies to clopen pieces. [`onto_piece` and `cover_piece`](lean/Cover.lean) ensure that every nonempty piece maps onto the closed unit disk, the distinct-root count decreases at each genuine split, and final radii are positive. This covers disconnected and critical levels and repeated roots without a regular-value hypothesis. The result is a finite cover of cost **at most 2**, not a sequence of covers of cost $2+\varepsilon$.

[`Erdos509.erdos_509_sharp`](lean/Sharp.lean#L65) separately rules out every smaller universal bound $b<2$. Choose $\max(0,b/2)<a<1$, put $P_0(z)=z$, and iterate $P_{k+1}=P_k^2-2a^{2^{k+1}}$. On $[-2a,2a]$ the bound $|P_k|\le2a^{2^k}$ eventually puts that interval inside a monic polynomial's closed unit lemniscate. Projecting the disks to the real axis costs at least $2a>b$ in total radii. Positive summable radii force the index set to be countable; no finiteness assumption enters this lower bound. Sharpness as the degree varies does not assert equality for any fixed polynomial.

To check the conclusion, inspect the definitions of [`Cover`](lean/Cover.lean) and [`Erdos509.BoundedDiscCover`](lean/Erdos509.lean#L42-L48), not just an axiom report. The conversion `Erdos509.ofComplexCover` copies all six fields into the generic metric-space structure of [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8/FormalConjectures/ErdosProblems/509.lean#L77-L80). The Lean endpoint imports neither the upstream problem file nor its unproved theorem. The [proof map](lean/README.md) gives the build instructions. No claim of external acceptance or priority follows from a local check.
