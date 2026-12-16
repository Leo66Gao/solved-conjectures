import Vertical

open Set Filter Topology MeasureTheory Real
noncomputable section
namespace Split509

/-- Cut at an interior point a. Shift the two half-lines in opposite
    directions. A negative displacement contracts the chosen interval. -/
def stretch (E : Set ℝ) (a e : ℝ) :=
  ((fun t => t + e) ⁻¹' (E ∩ Iic (a+e))) ∪ ((fun t => t + -e) ⁻¹' (E ∩ Ici (a-e)))

lemma stretch_mem {E : Set ℝ} {a e t : ℝ} :
    t ∈ stretch E a e ↔ (t+e ∈ E ∧ t ≤ a) ∨ (t-e ∈ E ∧ a ≤ t) := by
  simp [stretch,sub_eq_add_neg]

lemma compact_shift {E : Set ℝ} (h : IsCompact E) (e : ℝ) :
    IsCompact ((fun t => t+e) ⁻¹' E) := by
  have he : (fun t => t+e) ⁻¹' E = (fun t => t-e) '' E := by
    ext x
    exact ⟨fun hx => ⟨x+e,hx,add_sub_cancel_right _ _⟩,by
      rintro ⟨y,hy,rfl⟩; simpa using hy⟩
  rw [he]; exact h.image (by fun_prop)

lemma stretch_compact {E : Set ℝ} (h : IsCompact E) (a e : ℝ) :
    IsCompact (stretch E a e) :=
  (compact_shift (h.inter_right isClosed_Iic) e).union
    (compact_shift (h.inter_right isClosed_Ici) (-e))

lemma stretch_size {E : Set ℝ} (h : IsCompact E) (a e : ℝ) :
    volume.real (stretch E a e) =
      volume.real (E ∩ Iic (a+e)) + volume.real (E ∩ Ici (a-e)) := by
  let L := (fun t => t + e) ⁻¹' (E ∩ Iic (a+e))
  let R := (fun t => t + -e) ⁻¹' (E ∩ Ici (a-e))
  have hl : IsCompact L := compact_shift (h.inter_right isClosed_Iic) e
  have hr : IsCompact R := compact_shift (h.inter_right isClosed_Ici) (-e)
  have hz : L ∩ R ⊆ {a} := by
    rintro x ⟨⟨_,hx⟩,⟨_,hy⟩⟩
    change x + e ≤ a+e at hx
    change a-e ≤ x + -e at hy
    exact le_antisymm (by linarith : x ≤ a) (by linarith)
  have h0 : volume.real (L ∩ R) = 0 := by
    simp [Measure.real,measure_mono_null hz (measure_singleton a)]
  have he := measureReal_union_add_inter (μ := volume) hr.measurableSet
    hl.measure_ne_top hr.measure_ne_top
  rw [h0,add_zero] at he
  refine he.trans ?_
  simp only [Measure.real,L,R,measure_preimage_add_right]

theorem stretch_length {E : Set ℝ} {a e : ℝ} (h : IsCompact E) (he : 0 ≤ e)
    (hi : Icc (a-e) (a+e) ⊆ E) :
    volume.real (stretch E a e) = volume.real E + 2*e ∧
    volume.real (stretch E a (-e)) = volume.real E - 2*e := by
  have hu : (E ∩ Iic (a+e)) ∪ (E ∩ Ici (a-e)) = E := by
    ext x
    simp only [mem_union,mem_inter_iff,mem_Iic,mem_Ici,← and_or_left]
    exact and_iff_left_of_imp (fun _ => by by_cases h' : x ≤ a+e <;> [left;right] <;> linarith)
  have ht : E ∩ Iic (a+e) ∩ (E ∩ Ici (a-e)) = Icc (a-e) (a+e) :=
    Set.ext fun x => ⟨fun hx => ⟨hx.2.2,hx.1.2⟩,fun hx => ⟨⟨hi hx,hx.2⟩,⟨hi hx,hx.1⟩⟩⟩
  have h₁ := measureReal_union_add_inter (μ := volume)
    (h.inter_right (isClosed_Ici (a := a-e))).measurableSet
    (h.inter_right (isClosed_Iic (a := a+e))).measure_ne_top (h.inter_right isClosed_Ici).measure_ne_top
  rw [hu,ht,volume_real_Icc_of_le (by linarith)] at h₁
  have h₂ (u : ℝ) : volume.real (E ∩ Iic u) + volume.real (E ∩ Ici u) = volume.real E := by
    simpa [stretch,Iic_union_Ici,← inter_union_distrib_left] using (stretch_size h u 0).symm
  rw [stretch_size h,stretch_size h,sub_neg_eq_add,← sub_eq_add_neg]
  constructor <;> linarith [h₂ (a+e),h₂ (a-e)]

lemma stretch_indicator {E : Set ℝ} {a e : ℝ} (t : ℝ) (f : ℝ → ℝ)
    (hi : Icc (a-e) (a+e) ⊆ E) (he : 0 ≤ e) :
    (stretch E a e).indicator f t + (stretch E a (-e)).indicator f t =
      ((fun u => u + e) ⁻¹' E).indicator f t + ((fun u => u + -e) ⁻¹' E).indicator f t := by
  classical
  have ha := hi (left_mem_Icc.mpr (by linarith : a-e ≤ a+e))
  have hb := hi (right_mem_Icc.mpr (by linarith : a-e ≤ a+e))
  rcases lt_trichotomy t a with h|rfl|h
  · simp [indicator,stretch_mem,h.le,not_le.mpr h,sub_eq_add_neg]
  · simp [indicator,stretch_mem,ha,hb,← sub_eq_add_neg]
  · simp [indicator,stretch_mem,h.le,not_le.mpr h,sub_eq_add_neg,add_comm]

lemma stretch_Icc {y e : ℝ} (h : |e| ≤ y) :
    stretch (Icc (-y) y) 0 e = Icc (-(y+e)) (y+e) := by
  rw [abs_le] at h
  ext t
  simp only [stretch_mem,mem_Icc]
  constructor
  · rintro (⟨⟨_,_⟩,_⟩|⟨⟨_,_⟩,_⟩) <;> constructor <;> linarith
  · rintro ⟨_,_⟩
    rcases le_total t 0 with ht|ht
    · left; exact ⟨⟨by linarith,by linarith⟩,ht⟩
    · right; exact ⟨⟨by linarith,by linarith⟩,ht⟩

end Split509
