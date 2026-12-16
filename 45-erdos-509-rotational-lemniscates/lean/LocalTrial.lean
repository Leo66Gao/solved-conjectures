import Normalized
import RegUpper
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology
open scoped NNReal ENNReal
noncomputable section
namespace Split509
variable {q : ℂ[X]} {r x y : ℝ}


variable {a s v : ℝ}

variable {d u : ℝ} {w : ℝ → ℝ}

variable {p ε : ℝ}
variable {E E₁ E₂ : Set ℂ} {f : ℂ → ℝ} {z : ℂ}

lemma lip_piece (hc : IsClosed E) (hf : LocallyLipschitzOn E f) (z : ℂ) :
    ∃ (K : ℝ≥0) (r : ℝ), 0 < r ∧ LipschitzOnWith K f (ball z r ∩ E) := by
  by_cases hz : z ∈ E
  · obtain ⟨K,t,ht,hk⟩ := hf hz
    obtain ⟨r,hr,hu⟩ := Metric.mem_nhdsWithin_iff.mp ht
    exact ⟨K,r,hr,hk.mono hu⟩
  obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp (hc.isOpen_compl.mem_nhds hz)
  exact ⟨0,r,hr,LipschitzOnWith.of_dist_le_mul fun _ hv => False.elim (hu hv.1 hv.2)⟩

lemma lip_glue (h₁ : IsClosed E₁) (h₂ : IsClosed E₂) (hu : ∀ z, z ∈ E₁ ∨ z ∈ E₂)
    (hf₁ : LocallyLipschitzOn E₁ f) (hf₂ : LocallyLipschitzOn E₂ f) : LocallyLipschitz f := by
  intro z
  obtain ⟨K₁,r₁,hr₁,hl₁⟩ := lip_piece h₁ hf₁ z
  obtain ⟨K₂,r₂,hr₂,hl₂⟩ := lip_piece h₂ hf₂ z
  let K := max K₁ K₂
  let R := min r₁ r₂
  let S := ball z R
  have he : LipschitzOnWith K f (S ∩ E₁) := (hl₁.weaken (le_max_left _ K₂)).mono
    (fun _ h => ⟨ball_subset_ball (min_le_left _ _) h.1,h.2⟩)
  have ht : LipschitzOnWith K f (S ∩ E₂) := (hl₂.weaken (le_max_right K₁ _)).mono
    (fun _ h => ⟨ball_subset_ball (min_le_right _ _) h.1,h.2⟩)
  have hcross (u v : ℂ) (hx : u ∈ S) (hy : v ∈ S) (hu₁ : u ∈ E₁) (hv₂ : v ∈ E₂) :
      dist (f u) (f v) ≤ (K:ℝ) * dist u v := by
    obtain ⟨w,hw,hw₁,hw₂⟩ := isPreconnected_closed_iff.mp (convex_segment (𝕜:=ℝ) u v).isPreconnected
      E₁ E₂ h₁ h₂ (fun t _ => hu t) ⟨u,left_mem_segment ℝ _ _,hu₁⟩ ⟨v,right_mem_segment ℝ _ _,hv₂⟩
    have hw' : w ∈ S := (convex_ball z R).segment_subset hx hy hw
    have hd : dist u w + dist w v = dist u v := by
      obtain ⟨a,b,ha,hb,hab,rfl⟩ := hw
      have h₀ : u - (a • u + b • v) = b • (u-v) := by
        rw [smul_sub]
        have hu : a • u + b • u = u := by rw [←add_smul,hab,one_smul]
        linear_combination (norm := module) -hu
      have h₁ : a • u + b • v - v = a • (u-v) := by
        rw [smul_sub]
        have hv : a • v + b • v = v := by rw [←add_smul,hab,one_smul]
        linear_combination (norm := module) hv
      rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,h₀,h₁,norm_smul,norm_smul,
        Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb,←add_mul,add_comm b,hab,one_mul]
    exact (dist_triangle _ (f w) _).trans ((add_le_add
      (he.dist_le_mul u ⟨hx,hu₁⟩ w ⟨hw',hw₁⟩)
      (ht.dist_le_mul w ⟨hw',hw₂⟩ v ⟨hy,hv₂⟩)).trans_eq (by rw [←mul_add,hd]))
  refine ⟨K,S,ball_mem_nhds _ (lt_min hr₁ hr₂),LipschitzOnWith.of_dist_le_mul ?_⟩
  intro u hx v hy
  rcases hu u with h1|h1 <;> rcases hu v with h2|h2
  · exact he.dist_le_mul _ ⟨hx,h1⟩ _ ⟨hy,h2⟩
  · exact hcross u v hx hy h1 h2
  · rw [dist_comm,dist_comm u]; exact hcross v u hy hx h2 h1
  · exact ht.dist_le_mul _ ⟨hx,h1⟩ _ ⟨hy,h2⟩

lemma green_local_lipschitz (q : ℂ[X]) (hr : 0 < r) : LocallyLipschitz (green q r) := by
  let A (z : ℂ) := max (r^q.natDegree) ‖q.eval z‖
  let B (t : ℝ) := (q.natDegree:ℝ)⁻¹*(log t - log (r^q.natDegree))
  have hq : LocallyLipschitz (fun z => q.eval z) := fun z =>
    (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) q z (mem_univ _)).contDiffAt.exists_lipschitzOnWith
  have hc : LocallyLipschitz (fun _ : ℂ => r^q.natDegree) :=
    fun z => (contDiffAt_const (𝕜:=ℝ) (x:=z)).exists_lipschitzOnWith
  have hA : LocallyLipschitz A := hc.max (lipschitzWith_one_norm.locallyLipschitz.comp hq)
  intro z
  have hz : 0 < A z := (pow_pos hr q.natDegree).trans_le (le_max_left _ _)
  have hB : ContDiffAt ℝ 1 B (A z) := by
    exact contDiffAt_const.mul ((Real.contDiffAt_log.mpr hz.ne').sub contDiffAt_const)
  obtain ⟨K,t,ht,hk⟩ := hB.exists_lipschitzOnWith
  obtain ⟨L,u,hu,hl⟩ := hA z
  exact ⟨K*L,u ∩ A ⁻¹' t,inter_mem hu (hA.continuous.continuousAt.preimage_mem_nhds ht),
    hk.comp (hl.mono inter_subset_left) (fun _ h => h.2)⟩

lemma lip_smooth_region {V : Set (ℝ × ℝ)} {φ : ℂ → ℝ × ℝ} {M : ℝ × ℝ → ℝ}
    (hφ : LocallyLipschitz φ) (hV : MapsTo φ E V)
    (h : ∀ z ∈ E, ∃ f : ℝ × ℝ → ℝ, ContDiffAt ℝ 1 f (φ z) ∧
      ∀ᶠ u in 𝓝 (φ z), u ∈ V → M u = f u) :
    LocallyLipschitzOn E (M ∘ φ) := by
  intro z hz
  obtain ⟨f,hf,he⟩ := h z hz
  obtain ⟨L,u,hu,hL⟩ := hf.exists_lipschitzOnWith
  obtain ⟨K,t,ht,hK⟩ := hφ z
  let W := {u | u ∈ V → M u = f u}
  have hw : W ∈ 𝓝 (φ z) := he
  let S := (t ∩ φ ⁻¹' (u ∩ W)) ∩ E
  have hs : S ∈ 𝓝[E] z := by
    unfold S;rw [inter_comm]
    exact inter_mem_nhdsWithin E (inter_mem ht (hφ.continuous.continuousAt.preimage_mem_nhds (inter_mem hu hw)))
  have hb : LipschitzOnWith (L*K) (f ∘ φ) S :=
    hL.comp (hK.mono (fun _ hx => hx.1.1)) (fun _ hx => hx.1.2.1)
  have heq (x : ℂ) (hx : x ∈ S) : (M ∘ φ) x = (f ∘ φ) x := hx.1.2.2 (hV hx.2)
  refine ⟨L*K,S,hs,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  rw [heq x hx,heq y hy]
  exact hb.dist_le_mul x hx y hy

lemma trial_local_from_lower (h : Balanced q r) (hp : -2 < p) (hp' : p < 2)
    (hs : StarInput (profile q r) p)
    (lower : ∀ x s, 0 ≤ s → s ≤ b x → 2 ≤ |x| →
      ∃ f : ℝ × ℝ → ℝ, ContDiffAt ℝ 1 f (x,s) ∧
        ∀ᶠ u : ℝ × ℝ in 𝓝 (x,s), 2 ≤ |u.1| → 0 ≤ u.2 → u.2 ≤ b u.1 → F p u.1 u.2 = f u) :
    LocallyLipschitz (trialC q r p) := by
  let φ (z : ℂ) := (z.re, green q r z)
  let M (u : ℝ × ℝ) := F p u.1 u.2
  have hφ : LocallyLipschitz φ :=
    Complex.reCLM.lipschitz.locallyLipschitz.prodMk (green_local_lipschitz q h.radius)
  have hb : Continuous b := G_growth.cont.comp (continuous_id.prodMk (continuous_const (y:=(0:ℝ))))
  let E₁ : Set ℂ := {z | b z.re ≤ green q r z}
  let E₂ : Set ℂ := {z | 2 ≤ |z.re| ∧ green q r z ≤ b z.re}
  have h₁ : IsClosed E₁ := isClosed_le (hb.comp Complex.continuous_re) (green_continuous q h.radius)
  have h₂ : IsClosed E₂ := (isClosed_le continuous_const Complex.continuous_re.abs).inter
    (isClosed_le (green_continuous q h.radius) (hb.comp Complex.continuous_re))
  have hg (z : ℂ) : 0 ≤ green q r z := by
    simpa [profile,to_plane] using prof_nn h.degree h.radius z.re z.im
  refine lip_glue (f:=M ∘ φ) h₁ h₂ ?_ ?_ ?_
  · intro z
    rcases le_total (b z.re) (green q r z) with ht|ht
    · exact Or.inl ht
    rcases le_or_gt 2 |z.re| with hu|hu
    · exact Or.inr ⟨hu,ht⟩
    have h0 : b z.re = 0 := (slit_zero _).mpr (by simp [slit,hu.le])
    exact Or.inl (h0.le.trans (hg z))
  · apply lip_smooth_region (V:={u | b u.1 ≤ u.2}) hφ (fun _ hz => hz)
    intro z hz
    have he : z.re ≠ p ∨ green q r z ≠ 0 := by
      by_cases hh : z.re = p
      · right
        apply (green_pos h.degree h.radius _).ne'
        have ht := gap h.degree h.radius hs z.im
        rwa [← hh,to_plane] at ht
      exact Or.inl hh
    obtain ⟨f,hf,he⟩ := F_upper_extension hp hp' hz he
    exact ⟨f,hf.of_le le_top,he⟩
  · apply lip_smooth_region (V:={u | 2 ≤ |u.1| ∧ 0 ≤ u.2 ∧ u.2 ≤ b u.1}) hφ (fun z hz => ⟨hz.1,hg z,hz.2⟩)
    intro z hz
    obtain ⟨f,hf,he⟩ := lower z.re (green q r z) (hg z) hz.2 hz.1
    refine ⟨f,hf,?_⟩
    filter_upwards [he] with u hu
    exact fun h => hu h.1 h.2.1 h.2.2

#print axioms trial_local_from_lower
end Split509
