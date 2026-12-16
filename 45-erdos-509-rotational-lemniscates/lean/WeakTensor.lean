import WeakEnergy
import FluxPrimitive
open Polynomial Real Set Metric Filter Topology MeasureTheory Bornology InnerProductSpace
open scoped Gradient RealInnerProductSpace NNReal
noncomputable section
namespace Split509

open scoped ContDiff
namespace Weak

variable {q : ℂ[X]} {r : ℝ} {A L M B : Test}

/-- Three components of a compact energy test, with no restriction at s=0. -/
structure TensorTest (A L M : Test) : Prop where
  a : ContDiff ℝ ∞ A
  l : ContDiff ℝ ∞ L
  m : ContDiff ℝ ∞ M
  ka : HasCompactSupport A
  kl : HasCompactSupport L
  km : HasCompactSupport M

def diff (q : ℂ[X]) (r : ℝ) (B : Test) := atGraph (green q r) B - atGraph slitGreen B

def scalar (A L M : Test) := A - prim (dx L) + prim (prim (dx (dx M)))

lemma prim_int (hb : Balanced q r) (hB : ContDiff ℝ ∞ B) (hk : HasCompactSupport B) :
    Integrable (diff q r (prim B)) := by
  obtain ⟨_,hL⟩ := prim_lip hB.continuous hk
  exact diff_int hb (prim_smooth hB).continuous (compact_horiz hk).prim (hL B hB.continuous fun _ => le_rfl)

lemma twice_int (hb : Balanced q r) (hB : ContDiff ℝ ∞ B) (hk : HasCompactSupport B) :
    Integrable (diff q r (prim (prim B))) := by
  obtain ⟨_,hL⟩ := prim_prim_lip hB.continuous hk
  exact diff_int hb (prim_smooth (prim_smooth hB)).continuous (compact_horiz hk).prim.prim
    (hL B hB.continuous fun _ => le_rfl)

lemma prim_lim (hb : Balanced q r) (hB : ContDiff ℝ ∞ B) (hk : HasCompactSupport B) :
    Tendsto (fun n => ∫ z, diff q r (prim (mask n B)) z) atTop
      (𝓝 (∫ z, diff q r (prim B) z)) := by
  obtain ⟨_,hL⟩ := prim_lip hB.continuous hk
  obtain ⟨X,hX⟩ := compact_horiz hk
  refine diff_tendsto hb (fun n => (prim_smooth (mask_smooth n hB)).continuous)
    ⟨X,?_⟩ (fun n => hL _ (mask_smooth n hB).continuous (mask_bound _ _)) (mask_prim_lim hB)
  intro n u hu
  exact prim_zero (fun t _ => by rw [mask,hX (u.1,t) hu,mul_zero])

lemma twice_lim (hb : Balanced q r) (hB : ContDiff ℝ ∞ B) (hk : HasCompactSupport B) :
    Tendsto (fun n => ∫ z, diff q r (prim (prim (mask n B))) z) atTop
      (𝓝 (∫ z, diff q r (prim (prim B)) z)) := by
  obtain ⟨_,hL⟩ := prim_prim_lip hB.continuous hk
  obtain ⟨X,hX⟩ := compact_horiz hk
  refine diff_tendsto hb (fun n => (prim_smooth (prim_smooth (mask_smooth n hB))).continuous)
    ⟨X,?_⟩ (fun n => hL _ (mask_smooth n hB).continuous (mask_bound _ _)) (mask_twice_lim hB)
  intro n u hu
  exact prim_zero (fun _ _ => prim_zero (fun t _ => by rw [mask,hX (u.1,t) hu,mul_zero]))

lemma scalar_diff (q : ℂ[X]) (r : ℝ) (A L M : Test) :
    diff q r (scalar A L M) = diff q r A - diff q r (prim (dx L)) +
      diff q r (prim (prim (dx (dx M)))) := by
  ext z
  simp only [diff,scalar,atGraph,Pi.sub_apply,Pi.add_apply]
  ring

lemma TensorTest.scalar_int (ht : TensorTest A L M) (hb : Balanced q r) :
    Integrable (diff q r (scalar A L M)) := by
  rw [scalar_diff]
  have i₁ := ((green_energy hb).graph_int ht.a.continuous ht.ka).sub
    (slit_energy.graph_int ht.a.continuous ht.ka)
  exact (i₁.sub (prim_int hb (dx_inf ht.l) (compact_dx ht.kl))).add
    (twice_int hb (dx_inf (dx_inf ht.m)) (compact_dx (compact_dx ht.km)))

lemma TensorTest.scalar_integral (ht : TensorTest A L M) (hb : Balanced q r) :
    (∫ z, diff q r (scalar A L M) z) = (∫ z, diff q r A z) -
      (∫ z, diff q r (prim (dx L)) z) + (∫ z, diff q r (prim (prim (dx (dx M)))) z) := by
  have i₁ : Integrable (diff q r A) := ((green_energy hb).graph_int ht.a.continuous ht.ka).sub
    (slit_energy.graph_int ht.a.continuous ht.ka)
  have i₂ := prim_int hb (dx_inf ht.l) (compact_dx ht.kl)
  have i₃ := twice_int hb (dx_inf (dx_inf ht.m)) (compact_dx (compact_dx ht.km))
  rw [scalar_diff,integral_add' (i₁.sub i₂) i₃,integral_sub' i₁ i₂]

lemma TensorTest.masked (ht : TensorTest A L M) (n : ℕ) :
    TensorTest A (mask n L) (mask n M) :=
  ⟨ht.a,mask_smooth n ht.l,mask_smooth n ht.m,ht.ka,mask_compact n ht.kl,mask_compact n ht.km⟩

lemma TensorTest.scalar_limit (ht : TensorTest A L M) (hb : Balanced q r) :
    Tendsto (fun n => ∫ z, diff q r (scalar A (mask n L) (mask n M)) z) atTop
      (𝓝 (∫ z, diff q r (scalar A L M) z)) := by
  simp only [ht.scalar_integral hb,(ht.masked _).scalar_integral hb,
    dx_mask _ ht.l,dx_mask _ ht.m,dx_mask _ (dx_inf ht.m)]
  exact (tendsto_const_nhds.sub (prim_lim hb (dx_inf ht.l) (compact_dx ht.kl))).add
    (twice_lim hb (dx_inf (dx_inf ht.m)) (compact_dx (compact_dx ht.km)))

lemma TensorTest.kinetic (ht : TensorTest A L M) (h : ℂ → ℝ) :
    Weak.kinetic h A (prim L) (prim (prim M)) = pull h A L M := by
  ext z
  simp only [Weak.kinetic,ds_prim ht.l,ds_prim (prim_smooth ht.m),ds_prim ht.m,pull,
    Pi.add_apply,Pi.mul_apply]

lemma TensorTest.effective (ht : TensorTest A L M) :
    Weak.effective A (prim L) (prim (prim M)) = scalar A L M := by
  rw [Weak.effective,dx_prim ht.l,dx_prim (prim_smooth ht.m),dx_prim ht.m,
    dx_prim (prim_smooth (dx_inf ht.m)),dx_prim (dx_inf ht.m),scalar]

lemma TensorTest.pull_int (ht : TensorTest A L M) {h : ℂ → ℝ} (hh : Energy h) :
    Integrable (pull h A L M) :=
  hh.pull_int ht.a.continuous ht.ka ht.l.continuous ht.kl ht.m.continuous ht.km

lemma TensorTest.pull_limit (ht : TensorTest A L M) {h : ℂ → ℝ} (hh : Energy h) :
    Tendsto (fun n => ∫ z, pull h A (mask n L) (mask n M) z) atTop
      (𝓝 (∫ z, pull h A L M z)) :=
  hh.pull_lim ht.a.continuous ht.ka ht.l ht.kl ht.m ht.km

lemma TensorTest.balance_flat (ht : TensorTest A L M) (hb : Balanced q r)
    (hl : Flat L) (hm : Flat M) :
    (∫ z, pull (green q r) A L M z) - (∫ z, pull slitGreen A L M z) =
      (∫ z, diff q r (scalar A L M) z) := by
  have ig := ht.pull_int (green_energy hb)
  have is := ht.pull_int slit_energy
  have ic := ht.scalar_int hb
  rw [← integral_sub ig is, ← sub_eq_zero]
  change (∫ z, (pull (green q r) A L M - pull slitGreen A L M) z) - _ = _
  rw [← integral_sub' (ig.sub is) ic]
  apply remove_vertical ((ig.sub is).sub ic) (twice_int hb ht.m ht.km)
  intro χ hχ hk
  have hd {h : ℂ → ℝ} (hh : OffH h) := local_balance A
    ((prim_smooth (prim_smooth ht.m)).of_le
      (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top)))
    hm.prim.prim (compact_horiz ht.km).prim.prim
    ((prim_smooth ht.l).of_le (by simp)) hl.prim (compact_horiz ht.kl).prim hh hχ hk
  obtain ⟨i₁,e₁⟩ := hd (green_off (q := q) hb.radius)
  obtain ⟨i₂,e₂⟩ := hd slit_off
  refine Eq.trans (b := ∫ z, fluxTest (green q r) A (prim L) (prim (prim M)) χ z -
      fluxTest slitGreen A (prim L) (prim (prim M)) χ z) ?_ ?_
  · apply integral_congr_ae
    filter_upwards with z
    simp only [fluxTest,ht.kinetic,ht.effective,diff,Pi.sub_apply]
    ring
  rw [integral_sub i₁ i₂,e₁,e₂,sub_self]

/-- Global quadratic energy balance for the actual polynomial and slit Green
functions. The test tensor is arbitrary and need not vanish near the slit. -/
theorem TensorTest.balance (ht : TensorTest A L M) (hb : Balanced q r) :
    (∫ z, pull (green q r) A L M z) - (∫ z, pull slitGreen A L M z) =
      (∫ z, diff q r (scalar A L M) z) := by
  apply tendsto_nhds_unique ((ht.pull_limit (green_energy hb)).sub (ht.pull_limit slit_energy))
  exact (ht.scalar_limit hb).congr' (Eventually.of_forall fun n =>
    ((ht.masked n).balance_flat hb (mask_flat _ _) (mask_flat _ _)).symm)

end Weak
#print axioms Weak.TensorTest.balance
end Split509
