import CurtainWall
open Real Set Metric Filter Topology MeasureTheory Bornology
open scoped ContDiff
noncomputable section
namespace Split509.Weak
namespace Curtain
variable {f : ℝ → ℝ} {a b c d t x y s B D C p R S K : ℝ}
variable {g : ℝ → ℝ} {w h : Test} {u : Pt}

lemma wall_layers (hp : |p| < 2) (hR : 3 ≤ R) (hS : 2 ≤ S) (hB : 1 ≤ B)
    (hu : ∀ c x, |deriv (strip c) x| ≤ B ∧ |deriv (deriv (strip c)) x| ≤ B)
    (u : Pt) (hs : 0 ≤ u.2) : zeroJet (wall p R S) u ∨
    (1/S ≤ ‖u-(p,0)‖ ∧ ‖u-(p,0)‖ ≤ 2/S ∧
      |dx (wall p R S) u| ≤ B^2*S ∧ |ds (wall p R S) u| ≤ B^2*S ∧
      |dx (dx (wall p R S)) u| ≤ B^2*S^2 ∧ |dx (ds (wall p R S)) u| ≤ B^2*S^2 ∧
      |ds (ds (wall p R S)) u| ≤ B^2*S^2) ∨
    (R ≤ |u.1| ∧ |u.1| ≤ 2*R ∧ u.2 ≤ S+1 ∧ |dx (wall p R S) u| ≤ B^2/R ∧
      |ds (wall p R S) u| ≤ B^2 ∧ |dx (dx (wall p R S)) u| ≤ B^2/R^2 ∧
      |dx (ds (wall p R S)) u| ≤ B^2/R ∧ |ds (ds (wall p R S)) u| ≤ B^2) ∨
    (|u.1| ≤ R ∧ S ≤ u.2 ∧ u.2 ≤ S+1 ∧ dx (wall p R S) u = 0 ∧
      |ds (wall p R S) u| ≤ B^2 ∧ dx (dx (wall p R S)) u = 0 ∧
      dx (ds (wall p R S)) u = 0 ∧ |ds (ds (wall p R S)) u| ≤ B^2) := by
  have hr : 0 < R := by linarith
  have hσ : 0 < S := by linarith
  have hc : ContDiff ℝ ∞ (large R S) := box_c _ _ _ _
  have hd : ContDiff ℝ ∞ (hole p S) := box_c _ _ _ _
  rcases lt_or_ge ‖u-(p,0)‖ (1/S) with h|h
  · exact .inl (zero_jet (wall_eq_zero hp hR hS h))
  rcases le_or_gt ‖u-(p,0)‖ (2/S) with hn|hn
  · obtain ⟨hx,hy⟩ := small_box hp hR hS hn
    have hz := zero_jet (large_eq_one hr hx hy)
    have ht : jetBound (wall p R S) u (B^2) S S :=
      jet_sub_left hc hd hz (box_b hσ.le hσ.le zero_le_one hB hu p u)
    exact .inr (.inl ⟨h,hn,ht.1,ht.2.1,ht.2.2.1,by simpa only [mul_assoc,sq] using
      ht.2.2.2.1,ht.2.2.2.2⟩)
  have hz := zero_jet (hole_eq_zero hσ hn)
  by_cases ho : 2*R < |u.1| ∨ S+1 < |u.2|
  · exact .inl (jet_sub_zero hc hd (zero_jet (large_eq_zero hr hσ.le ho)) hz)
  push Not at ho
  obtain ⟨hx,hy⟩ := ho
  have hτ : u.2 ≤ S+1 := (le_abs_self _).trans hy
  have ht : jetBound (wall p R S) u (B^2) R⁻¹ 1 :=
    jet_sub_right hc hd hz (box_b (inv_pos.mpr hr).le zero_le_one hσ.le hB hu 0 u)
  simp only [jetBound,mul_one,one_pow,inv_pow,←div_eq_mul_inv] at ht
  rcases le_or_gt R |u.1| with ha|ha
  · exact .inr (.inr (.inl ⟨ha,hx,hτ,ht⟩))
  rcases lt_or_ge u.2 S with hy'|hy'
  · exact .inl (jet_sub_zero hc hd (zero_jet
      (large_eq_one hr ha (by rwa [abs_of_nonneg hs]))) hz)
  have he : |R⁻¹*(u.1-0)| < 1 := by
    rwa [sub_zero,abs_mul,abs_of_pos (inv_pos.mpr hr),inv_mul_lt_iff₀ hr,mul_one]
  obtain ⟨ha₁,ha₂,ha₃⟩ := box_dx_flat (b := 1) (c := S) (u := u) he
  refine .inr (.inr (.inr ⟨ha.le,hy',hτ,?_,ht.2.1,?_,?_,ht.2.2.2.2⟩))
  · rw [wall,sub_x hc hd,Pi.sub_apply,hz.1,sub_zero];exact ha₁
  · rw [wall,sub_x hc hd,sub_x (dx_inf hc) (dx_inf hd),Pi.sub_apply,
      hz.2.2.1,sub_zero];exact ha₂
  rw [wall,sub_s hc hd,sub_x (ds_inf hc) (ds_inf hd),Pi.sub_apply,
      hz.2.2.2.1,sub_zero];exact ha₃

end Curtain

/-- Smooth compact exhaustion adapted to the pole and the two tails. -/
theorem exists_exhaust {p : ℝ} (hp : -2 < p) (hp' : p < 2) {K:ℝ} (hK : 1 ≤ K) :
    ∃ C>0, ∀ᶠ S : ℝ in atTop, ∃ χ : Test, Exhaust p K C S χ := by
  obtain ⟨B,hB,hu⟩ := Curtain.strip_b
  have h : |p| < 2 := abs_lt.mpr ⟨hp,hp'⟩
  refine ⟨B^2,by nlinarith,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ)] with S hS
  have hR : 3 ≤ K*exp S := by
    exact (show 3 ≤ exp S by linarith [add_one_le_exp S]).trans
      (le_mul_of_one_le_left (exp_pos S).le hK)
  refine ⟨Curtain.wall p (K*exp S) S,Curtain.wall_c _ _ _,Curtain.wall_compact h hR hS,
    Curtain.wall_pole h hR hS,fun u => (Curtain.wall_range h hR hS u).1,
    fun u => (Curtain.wall_range h hR hS u).2,fun x => Curtain.wall_edge _ _ x hS,
    fun _ => Curtain.wall_core hR hS,Curtain.wall_lip h hS hB hu _,
    Curtain.wall_layers h hR hS hB hu⟩

#print axioms exists_exhaust
end Split509.Weak
