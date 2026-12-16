import Lemniscate
import Mathlib.Analysis.Complex.Liouville

open Polynomial Set Metric
noncomputable section
namespace Split509

lemma norm_eval_factors {q : ℂ[X]} (hm : q.Monic) (z : ℂ) :
    ‖q.eval z‖ = (q.roots.map (fun x => ‖z-x‖)).prod := by
  rw [(IsAlgClosed.splits q).eval_eq_prod_roots_of_monic hm]
  exact (map_multiset_prod (normHom : ℂ →*₀ ℝ) _).trans (by rw [Multiset.map_map]; rfl)

/-- Absolute value of the resultant, computed in either order. -/
theorem norm_resultant {p q : ℂ[X]} (hp : p.Monic) (hq : q.Monic) :
    (p.roots.map (fun z => ‖q.eval z‖)).prod =
    (q.roots.map (fun z => ‖p.eval z‖)).prod := by
  simp_rw [norm_eval_factors hq, norm_eval_factors hp]
  rw [Multiset.prod_map_prod_map (f := fun a b => ‖a-b‖)]
  conv_rhs => enter [1,1,z,1,1,w]; rw [norm_sub_rev]

lemma multiset_constant (s : Multiset ℂ) (a : ℝ) :
    (s.map (fun _ => a)).prod = a^s.card := by
  rw [Multiset.map_const', Multiset.prod_replicate]

/-- If p is small on the q-lemniscate, its resultant with q-w is small
    on the whole boundary circle in the w-plane. -/
theorem resultant_bound {q p : ℂ[X]} {r b : ℝ} (hm : q.Monic) (hn : q.natDegree ≠ 0)
    (hp : p.Monic) (hb : ∀ z ∈ body q r, ‖p.eval z‖ ≤ b)
    {w : ℂ} (hw : ‖w‖ = r^q.natDegree) :
    (p.roots.map (fun z => ‖q.eval z - w‖)).prod ≤ b^q.natDegree := by
  have hm' := hm.sub_of_left ((degree_C_le (a := w)).trans_lt
    (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hn)))
  have he := norm_resultant hp hm'
  simp only [eval_sub,eval_C] at he
  rw [he]
  have hc : (q-C w).roots.card = q.natDegree :=
    (IsAlgClosed.splits _).natDegree_eq_card_roots.symm.trans natDegree_sub_C
  conv_rhs => rw [← hc, ← multiset_constant]
  apply Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => norm_nonneg _)
  intro z hz
  have h : (q-C w).eval z = 0 := (mem_roots hm'.ne_zero).mp hz
  rw [eval_sub,eval_C,sub_eq_zero] at h
  exact hb z (show ‖q.eval z‖ ≤ r^q.natDegree by rw [h,hw])

/-- The reflected product has no singularity at the origin. -/
def reflected (s : Multiset ℂ) (q : ℂ[X]) (t : ℝ) (u : ℂ) :=
  (s.map (fun z => (t : ℂ) - u * q.eval z)).prod

lemma reflected_diff (s : Multiset ℂ) (q : ℂ[X]) (t : ℝ) :
    Differentiable ℂ (reflected s q t) := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [show reflected 0 q t = fun _ => 1 by funext u; simp [reflected]]
    exact differentiable_const _
  | @cons a s ih =>
    have he : reflected (a ::ₘ s) q t = fun u => ((t : ℂ) - u*q.eval a) * reflected s q t u := by
      ext u
      simp [reflected]
    rw [he]
    exact Differentiable.mul (by fun_prop) ih

lemma reflected_norm (s : Multiset ℂ) (q : ℂ[X]) (t : ℝ) {u : ℂ} (hu : ‖u‖ = 1) :
    ‖reflected s q t u‖ = (s.map (fun z => ‖q.eval z - (t : ℂ)/u‖)).prod := by
  have hne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; simp)
  have he (z : ℂ) : ‖(t : ℂ) - u*q.eval z‖ = ‖q.eval z - (t : ℂ)/u‖ := by
    rw [norm_sub_rev (t : ℂ), show u*q.eval z - t = u*(q.eval z - t/u) by field_simp,
      norm_mul, hu, one_mul]
  unfold reflected
  change (normHom : ℂ →*₀ ℝ) _ = _
  rw [map_multiset_prod,Multiset.map_map]
  simp [he]

/-- The normalization in green_infinity is also the extremal monic norm.
    No identification of abstract logarithmic energy with a Chebyshev
    constant is needed here. -/
theorem cap_body {q : ℂ[X]} (hm : q.Monic) (hn : q.natDegree ≠ 0)
    {r : ℝ} (hr : 0 < r) : cap (body q r) = r := by
  have hmem : r ∈ {s : ℝ | 0 ≤ s ∧ ∃ p : ℂ[X], p.Monic ∧ p.natDegree ≠ 0 ∧
      ∀ z ∈ body q r, ‖p.eval z‖ ≤ s^p.natDegree} := ⟨hr.le,q,hm,hn,fun _ hz => hz⟩
  apply le_antisymm (csInf_le ⟨0,fun _ h => h.1⟩ hmem)
  apply le_csInf ⟨_,hmem⟩
  rintro s ⟨hs,p,hp,hpn,hb⟩
  let t := r^q.natDegree
  have ht : 0 < t := pow_pos hr _
  have hx : ∀ u ∈ sphere (0 : ℂ) 1, ‖reflected p.roots q t u‖ ≤ (s^p.natDegree)^q.natDegree := by
    intro u hu
    have hu' : ‖u‖ = 1 := by simpa [mem_sphere] using hu
    rw [reflected_norm _ _ _ hu']
    exact resultant_bound hm hn hp hb (by rw [norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos ht,hu',div_one])
  have hd := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 0
    (by norm_num : (0 : ℝ) < 1) (reflected_diff p.roots q t).diffContOnCl hx
  have he : reflected p.roots q t 0 = (t : ℂ)^p.natDegree := by
    simp [reflected,Multiset.map_const',Multiset.prod_replicate,
      (IsAlgClosed.splits p).natDegree_eq_card_roots]
  have hpow : t^p.natDegree ≤ (s^p.natDegree)^q.natDegree := by
    simpa [he,norm_pow,Real.norm_eq_abs,abs_of_pos ht] using hd
  unfold t at hpow
  rw [← pow_mul, ← pow_mul, Nat.mul_comm p.natDegree] at hpow
  by_contra! h
  exact (pow_lt_pow_left₀ h hs (Nat.mul_ne_zero hn hpn)).not_ge hpow

theorem cap_unit {q : ℂ[X]} (hm : q.Monic) (hn : q.natDegree ≠ 0) :
    cap (level q) = 1 := by
  simpa [body,level] using cap_body hm hn (show (0:ℝ) < 1 by norm_num)

end Split509
