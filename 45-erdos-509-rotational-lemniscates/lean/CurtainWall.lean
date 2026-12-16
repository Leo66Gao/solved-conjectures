import CurtainJet
open Real Set Metric Filter Topology MeasureTheory Bornology
open scoped ContDiff
noncomputable section
namespace Split509.Weak
namespace Curtain
variable {f : ℝ → ℝ} {a b c d t x y s B D C p R S K : ℝ}
variable {g : ℝ → ℝ} {w h : Test} {u : Pt}

def large (R S : ℝ) := box 0 R⁻¹ 1 S
def hole (p S : ℝ) := box p S S 1
def wall (p R S : ℝ) := large R S - hole p S

lemma wall_c (p R S : ℝ) : ContDiff ℝ ∞ (wall p R S) :=
  (box_c _ _ _ _).sub (box_c _ _ _ _)

lemma gap_norm (u : Pt) (p : ℝ) : ‖u-(p,0)‖ = max |u.1-p| |u.2| := by
  simp [Prod.norm_def]

lemma large_one (hR : 0 < R) (hx : |u.1| ≤ R) (hy : |u.2| ≤ S) :
    large R S u = 1 := by
  refine box_inside ?_ (by simpa using hy)
  rw [sub_zero, abs_mul,abs_of_pos (inv_pos.mpr hR),inv_mul_le_iff₀ hR,mul_one]
  exact hx

lemma large_zero (hR : 0 < R) (hS : 0 ≤ S) (h : 2*R ≤ |u.1| ∨ S+1 ≤ |u.2|) :
    large R S u = 0 := by
  apply box_outside hS
  rw [sub_zero,abs_mul,abs_of_pos (inv_pos.mpr hR),le_inv_mul_iff₀ hR,one_mul,mul_comm R]
  exact h

lemma hole_one (hS : 0 < S) (h : ‖u-(p,0)‖ ≤ 1/S) : hole p S u = 1 := by
  rw [gap_norm,max_le_iff] at h
  refine box_inside ?_ ?_ <;> rw [abs_mul,abs_of_pos hS,mul_comm]
  · exact (le_div_iff₀ hS).mp h.1
  · exact (le_div_iff₀ hS).mp h.2

lemma hole_zero (hS : 0 < S) (h : 2/S ≤ ‖u-(p,0)‖) : hole p S u = 0 := by
  apply box_outside zero_le_one
  rw [abs_mul,abs_mul,abs_of_pos hS,show (1:ℝ)+1 = 2 by norm_num]
  rw [gap_norm,le_max_iff] at h
  exact h.imp (fun a => by rw [mul_comm];exact (div_le_iff₀ hS).mp a)
    (fun a => by rw [mul_comm];exact (div_le_iff₀ hS).mp a)

lemma small_box (hp : |p| < 2) (hR : 3 ≤ R) (hS : 2 ≤ S)
    (h : ‖u-(p,0)‖ ≤ 2/S) : |u.1| < R ∧ |u.2| < S := by
  rw [gap_norm,max_le_iff] at h
  have hh : 2/S ≤ 1 := (div_le_one (by linarith)).mpr hS
  exact ⟨by linarith [abs_sub_abs_le_abs_sub u.1 p,h.1],by linarith [h.2]⟩

lemma large_eq_one (hR : 0 < R) (hx : |u.1| < R) (hy : |u.2| < S) :
    large R S =ᶠ[𝓝 u] fun _ => 1 := by
  filter_upwards [continuousAt_fst.abs.eventually (gt_mem_nhds hx),
    continuousAt_snd.abs.eventually (gt_mem_nhds hy)] with v hv hw
  exact large_one hR hv.le hw.le

lemma large_eq_zero (hR : 0 < R) (hS : 0 ≤ S)
    (h : 2*R < |u.1| ∨ S+1 < |u.2|) : large R S =ᶠ[𝓝 u] fun _ => 0 := by
  rcases h with hx|hy
  · filter_upwards [continuousAt_fst.abs.eventually (lt_mem_nhds hx)] with v hv
    exact large_zero hR hS (.inl hv.le)
  filter_upwards [continuousAt_snd.abs.eventually (lt_mem_nhds hy)] with v hv
  exact large_zero hR hS (.inr hv.le)

lemma hole_eq_zero (hS : 0 < S) (h : 2/S < ‖u-(p,0)‖) :
    hole p S =ᶠ[𝓝 u] fun _ => 0 := by
  filter_upwards [(continuousAt_id.sub continuousAt_const).norm.eventually
    (lt_mem_nhds h)] with v hv
  exact hole_zero hS hv.le

lemma wall_eq_zero (hp : |p| < 2) (hR : 3 ≤ R) (hS : 2 ≤ S)
    (h : ‖u-(p,0)‖ < 1/S) : wall p R S =ᶠ[𝓝 u] fun _ => 0 := by
  have hh : 0 < S := by linarith
  obtain ⟨hx,hy⟩ := small_box hp hR hS (h.le.trans
    (div_le_div_of_nonneg_right (by norm_num) hh.le))
  filter_upwards [large_eq_one (by linarith : 0 < R) hx hy,
    (continuousAt_id.sub continuousAt_const).norm.eventually (gt_mem_nhds h)] with v hv hw
  rw [wall,Pi.sub_apply,hole_one (u := v) hh hw.le,hv,sub_self]

lemma wall_range (hp : |p| < 2) (hR : 3 ≤ R) (hS : 2 ≤ S) (u : Pt) :
    0 ≤ wall p R S u ∧ wall p R S u ≤ 1 := by
  obtain ⟨hl,hu⟩ : 0 ≤ large R S u ∧ large R S u ≤ 1 :=
    box_range (by linarith : 0 ≤ S) _ _ _ _
  obtain ⟨hl',hu'⟩ : 0 ≤ hole p S u ∧ hole p S u ≤ 1 := box_range zero_le_one _ _ _ _
  rw [wall,Pi.sub_apply]
  refine ⟨sub_nonneg.mpr ?_,by linarith⟩
  rcases le_total (2/S) ‖u-(p,0)‖ with h|h
  · rw [hole_zero (by linarith : 0 < S) h];exact hl
  obtain ⟨hx,hy⟩ := small_box hp hR hS h
  rw [large_one (by linarith : 0 < R) hx.le hy.le]
  exact hu'

lemma wall_pole (hp : |p| < 2) (hR : 3 ≤ R) (hS : 2 ≤ S) :
    (p,0) ∉ tsupport (wall p R S) := by
  rw [notMem_tsupport_iff_eventuallyEq]
  exact wall_eq_zero hp hR hS (by rw [sub_self,norm_zero];exact one_div_pos.mpr (by linarith))

lemma wall_compact (hp : |p| < 2) (hR : 3 ≤ R) (hS : 2 ≤ S) :
    HasCompactSupport (wall p R S) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Pt) (2*R+S+1))
  intro u hu
  rw [mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  by_contra! h
  have ha : 2*R < |u.1| ∨ S+1 < |u.2| := by
    rcases lt_max_iff.mp h with h|h
    · exact .inl (by linarith)
    exact .inr (by linarith)
  have he : 2/S ≤ ‖u-(p,0)‖ := by
    by_contra! hh
    obtain ⟨hx,hy⟩ := small_box hp hR hS hh.le
    rcases ha with h|h <;> linarith
  exact hu (by rw [wall,Pi.sub_apply,(large_eq_zero (by linarith : 0 < R)
    (by linarith : 0 ≤ S) ha).eq_of_nhds,hole_zero (by linarith : 0 < S) he,sub_self])

lemma wall_core (hR : 3 ≤ R) (hS : 2 ≤ S) (h : 2/S ≤ ‖u-(p,0)‖)
    (hx : |u.1| ≤ R) (hy : |u.2| ≤ S) : wall p R S u = 1 := by
  rw [wall,Pi.sub_apply,large_one (by linarith : 0 < R) hx hy,
    hole_zero (by linarith : 0 < S) h,sub_zero]

lemma wall_edge (p R x : ℝ) (hS : 2 ≤ S) : ds (wall p R S) (x,0) = 0 := by
  rw [wall,large,hole,sub_s (box_c _ _ _ _) (box_c _ _ _ _),Pi.sub_apply,
    box_edge (by linarith : 0 < S),box_edge zero_lt_one,sub_zero]

lemma wall_lip (hp : |p| < 2) (hS : 2 ≤ S) (hB : 1 ≤ B)
    (hu : ∀ c x, |deriv (strip c) x| ≤ B ∧ |deriv (deriv (strip c)) x| ≤ B)
    (R x s t : ℝ) (hx : 3 ≤ |x| ∨ 3 ≤ min s t) :
    |wall p R S (x,s)-wall p R S (x,t)| ≤ B^2 * |s-t| := by
  have he (y : ℝ) (hy : 3 ≤ |x| ∨ 3 ≤ y) : hole p S (x,y) = 0 := by
    apply hole_zero (by linarith)
    by_contra! h
    obtain ⟨h₁,_⟩ := small_box hp (R := 3) le_rfl hS h.le
    change |x| < 3 at h₁
    have hc : 2/S ≤ 1 := (div_le_one (by linarith)).mpr hS
    rw [gap_norm] at h
    have ht : |y| < 1 := (le_max_right _ _).trans_lt (h.trans_le hc)
    exact hy.elim h₁.not_ge (fun h => by linarith [le_abs_self y])
  rw [wall, Pi.sub_apply,Pi.sub_apply,he s (hx.imp_right (fun h => (le_min_iff.mp h).1)),
    he t (hx.imp_right (fun h => (le_min_iff.mp h).2)),sub_zero,sub_zero,
    large,box,rect,rect]

  simp only [← mul_sub, abs_mul]
  have hw : |window 0 R⁻¹ 1 x| ≤ 1 := by
    obtain ⟨hl,hu⟩ := strip_range zero_le_one (R⁻¹*(x-0))
    rw [window,abs_of_nonneg hl];exact hu
  exact (mul_le_of_le_one_left (abs_nonneg _) hw).trans ((window_lip hu S s t).trans
    (mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _)))

#print axioms wall_lip
#print axioms wall_compact
end Curtain
end Split509.Weak
