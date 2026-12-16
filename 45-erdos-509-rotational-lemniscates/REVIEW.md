# Historical guide to the earlier revision of Erdős #509

> This guide follows the page and equation numbers of the earlier capacity-split manuscript. For the Lean-verified proof, see the [new manuscript](verified-route.pdf), [formal proof map](lean/README.md) and [response to the four analytic questions](REFEREE-RESPONSE.md).

The [public review](https://erdosproblemaday.com/submission/mswnvc) concerns [commit 9b22115](https://github.com/Leo66Gao/solved-conjectures/commit/9b2211574bde9838a218c26099c78cbfcc7dbfa3). The [revised paper](capacity-split.pdf) preserves equation numbers (1)–(13).

## 1. The star function, pages 3–5

Section 2.1 selects a minimizer containing an interval. Integrating the difference of two translated indicators on $[a,R]$ gives the gain in (4). Section 2.2 displays the combined integrand before using Fubini. The two logarithms are never integrated separately on the tails. The partition of the symmetric difference is performed at a fixed angle, so no measurable selection in the angle is used.

Section 2.3 adds a small multiple of $y+2y^2-X^2$ on a rectangle centered horizontally on the line under consideration. Its circle average exceeds its center value by $\rho^2/2$. This gives the linear lower bound at the maximizing line directly.

## 2. The atom in (10), pages 6–7

The trace of $J$ is continuous. Differentiating the two traces of $P$ twice along the moving interface yields the jump in the first derivative of $J$. The sign depends on using upper minus lower throughout. The result is $-b''(F_s^+-F_s^-)^2$. The primitive $(u-s)j'(u)-j(u)$ accounts for the atom exactly once, including the case $s=b$. The finite upper limit is kept until the terminal terms are estimated by (13).

## 3. Cancellation in (12), pages 2 and 8

Section 1.1 splits the boundary into finitely many arcs with monotone real coordinate. The projected measure has an integrable density. Section 4.1 integrates the derivative of $dD'-d'D$ between exceptional points. At $p$, both traces vanish by the explicit bound $O(|x-p|(1+|\log|x-p||))$. At the other exceptional points the traces agree. This avoids assigning a distributional second derivative to $D$ across $p$.

## 4. Regularity and integration by parts, pages 9–13

Sections 5.1–5.5 separate estimates in parameter space from the estimates after substitution. Section 5.6 states the two convergence modes needed for the product rule. Section 5.7 estimates each cutoff error in (14). Section 5.8 takes the thickness of the outer annulus to zero at fixed radius, then sends the radius to infinity, and evaluates the three comparison integrals individually.

## 5. Exact attainment, pages 2 and 13–14

Section 1.1 treats critical boundary points using the local coordinate in which the logarithm of the normalized polynomial is a power. Section 6 works directly on the closed unit lemniscate. Every nonempty clopen piece maps onto the closed unit disk, so the number of distinct roots strictly decreases on both sides of each split. The compact-set consequence on page 14 concerns an infimum. The polynomial theorem gives an actual cover.
