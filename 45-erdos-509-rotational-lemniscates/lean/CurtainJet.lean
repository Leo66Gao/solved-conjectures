import Curtain
open Real Set Metric Filter Topology MeasureTheory Bornology
open scoped ContDiff
noncomputable section
namespace Split509.Weak
namespace Curtain
variable {f : ℝ → ℝ} {a b c d t x y s B D C p R S K : ℝ}
variable {g : ℝ → ℝ} {w h : Test} {u : Pt}

def rect (f g : ℝ → ℝ) : Test := fun u => f u.1 * g u.2

lemma rect_c (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (rect f g) :=
  (hf.comp contDiff_fst).mul (hg.comp contDiff_snd)

lemma rect_x (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    dx (rect f g) = rect (deriv f) g := by
  ext ⟨x,s⟩
  exact (dx_eq ((rect_c hf hg).differentiable (by simp)) x s).unique
    ((hder hf x).mul_const (g s))

lemma rect_s (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ds (rect f g) = rect f (deriv g) := by
  ext ⟨x,s⟩
  exact (ds_eq ((rect_c hf hg).differentiable (by simp)) x s).unique
    ((hder hg s).const_mul (f x))

lemma sub_x (hw : ContDiff ℝ ∞ w) (hh : ContDiff ℝ ∞ h) :
    dx (w-h) = dx w-dx h := by
  ext ⟨x,s⟩
  exact (dx_eq ((hw.sub hh).differentiable (by simp)) x s).unique
    ((dx_eq (hw.differentiable (by simp)) x s).sub (dx_eq (hh.differentiable (by simp)) x s))

lemma sub_s (hw : ContDiff ℝ ∞ w) (hh : ContDiff ℝ ∞ h) :
    ds (w-h) = ds w-ds h := by
  ext ⟨x,s⟩
  exact (ds_eq ((hw.sub hh).differentiable (by simp)) x s).unique
    ((ds_eq (hw.differentiable (by simp)) x s).sub (ds_eq (hh.differentiable (by simp)) x s))

def zeroJet (w : Test) (u : Pt) :=
  dx w u = 0 ∧ ds w u = 0 ∧ dx (dx w) u = 0 ∧ dx (ds w) u = 0 ∧ ds (ds w) u = 0

def jetBound (w : Test) (u : Pt) (C a b : ℝ) :=
  |dx w u| ≤ C*a ∧ |ds w u| ≤ C*b ∧ |dx (dx w) u| ≤ C*a^2 ∧
  |dx (ds w) u| ≤ C*a*b ∧ |ds (ds w) u| ≤ C*b^2

lemma zero_jet {v : ℝ} (he : w =ᶠ[𝓝 u] fun _ => v) : zeroJet w u := by
  have hx : dx w =ᶠ[𝓝 u] 0 := by
    filter_upwards [he.fderiv (𝕜 := ℝ)] with a ha
    rw [dx,ha];simp
  have hs : ds w =ᶠ[𝓝 u] 0 := by
    filter_upwards [he.fderiv (𝕜 := ℝ)] with a ha
    rw [ds,ha];simp
  refine ⟨hx.eq_of_nhds, hs.eq_of_nhds,?_,?_,?_⟩
  · rw [dx,hx.fderiv_eq]; simp
  · rw [dx,hs.fderiv_eq]; simp
  · rw [ds,hs.fderiv_eq]; simp

lemma jet_sub_zero (hw : ContDiff ℝ ∞ w) (hh : ContDiff ℝ ∞ h)
    (zw : zeroJet w u) (zh : zeroJet h u) : zeroJet (w-h) u := by
  obtain ⟨a,b,c,d,e⟩ := zw
  obtain ⟨A,B,C,D,E⟩ := zh
  simp only [zeroJet,sub_x hw hh,sub_s hw hh,sub_x (dx_inf hw) (dx_inf hh),
    sub_x (ds_inf hw) (ds_inf hh),sub_s (ds_inf hw) (ds_inf hh),Pi.sub_apply,
    a,b,c,d,e,A,B,C,D,E,sub_zero,and_self]

lemma jet_sub_right (hw : ContDiff ℝ ∞ w) (hh : ContDiff ℝ ∞ h)
    (zh : zeroJet h u) (bw : jetBound w u C a b) : jetBound (w-h) u C a b := by
  obtain ⟨i,j,k,l,m⟩ := zh
  simpa only [jetBound,sub_x hw hh,sub_s hw hh,sub_x (dx_inf hw) (dx_inf hh),
    sub_x (ds_inf hw) (ds_inf hh),sub_s (ds_inf hw) (ds_inf hh),Pi.sub_apply,
    i,j,k,l,m,sub_zero] using bw

lemma jet_sub_left (hw : ContDiff ℝ ∞ w) (hh : ContDiff ℝ ∞ h)
    (zw : zeroJet w u) (bh : jetBound h u C a b) : jetBound (w-h) u C a b := by
  obtain ⟨i,j,k,l,m⟩ := zw
  simpa only [jetBound,sub_x hw hh,sub_s hw hh,sub_x (dx_inf hw) (dx_inf hh),
    sub_x (ds_inf hw) (ds_inf hh),sub_s (ds_inf hw) (ds_inf hh),Pi.sub_apply,
    i,j,k,l,m,zero_sub,abs_neg] using bh

def box (p a b c : ℝ) := rect (window p a 1) (window 0 b c)

lemma box_c (p a b c : ℝ) : ContDiff ℝ ∞ (box p a b c) :=
  rect_c (window_smooth _ _ _) (window_smooth _ _ _)

lemma box_b (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hB : 1 ≤ B)
    (hu : ∀ c x, |deriv (strip c) x| ≤ B ∧ |deriv (deriv (strip c)) x| ≤ B)
    (p : ℝ) (u : Pt) : jetBound (box p a b c) u (B^2) a b := by
  have hf := window_smooth p a 1
  have hg := window_smooth 0 b c
  simp only [jetBound,box,rect_x hf hg,rect_s hf hg,rect_x (d_inf hf) hg,
    rect_x hf (d_inf hg),rect_s hf (d_inf hg),rect,abs_mul]
  have hx : |window p a 1 u.1| ≤ B*1 := by
    obtain ⟨hn,h⟩ := strip_range zero_le_one (a*(u.1-p))
    rw [window,abs_of_nonneg hn,mul_one];exact h.trans hB
  have hy : |window 0 b c u.2| ≤ B*1 := by
    obtain ⟨hn,h⟩ := strip_range hc (b*(u.2-0))
    rw [window,abs_of_nonneg hn,mul_one];exact h.trans hB
  obtain ⟨h₁,h₂⟩ := window_b ha hu p 1 u.1
  obtain ⟨h₃,h₄⟩ := window_b hb hu 0 c u.2
  have ht {x y a b : ℝ} (h : |x| ≤ B*a) (h' : |y| ≤ B*b) :
      |x| * |y| ≤ B^2*a*b := by
    calc
      _ ≤ B*a*(B*b) := mul_le_mul h h' (abs_nonneg _) ((abs_nonneg _).trans h)
      _ = _ := by ring
  exact ⟨by simpa only [mul_one] using ht h₁ hy,by simpa only [mul_one] using ht hx h₃,
    by simpa only [mul_one] using ht h₂ hy,ht h₁ h₃,by simpa only [mul_one] using ht hx h₄⟩

lemma box_range (hc : 0 ≤ c) (p a b : ℝ) (u : Pt) :
    0 ≤ box p a b c u ∧ box p a b c u ≤ 1 := by
  obtain ⟨hl,hu⟩ := strip_range zero_le_one (a*(u.1-p))
  obtain ⟨hl',hu'⟩ := strip_range hc (b*(u.2-0))
  exact ⟨mul_nonneg hl hl',(mul_le_one₀ hu hl' hu')⟩

lemma box_inside (h : |a*(u.1-p)| ≤ 1) (h' : |b*u.2| ≤ c) :
    box p a b c u = 1 := by
  rw [box,rect,window,window,sub_zero,strip_one h,strip_one h',one_mul]

lemma box_outside (hc : 0 ≤ c) (h : 2 ≤ |a*(u.1-p)| ∨ c+1 ≤ |b*u.2|) :
    box p a b c u = 0 := by
  rw [box,rect,window,window,sub_zero]
  rcases h with h|h
  · rw [strip_zero zero_le_one (show 1+1 ≤ |a*(u.1-p)| by linarith),zero_mul]
  rw [strip_zero hc h,mul_zero]

lemma box_edge (hc : 0 < c) (p a b x : ℝ) : ds (box p a b c) (x,0) = 0 := by
  rw [box,rect_s (window_smooth _ _ _) (window_smooth _ _ _),rect]
  have h := (window_flat (a := b) (p := 0) (x := 0)
    (show |b*(0-0)| < c by simpa using hc)).1
  change _ * deriv (window 0 b c) 0 = 0
  rw [h,mul_zero]

lemma box_dx_flat (h : |a*(u.1-p)| < 1) :
    dx (box p a b c) u = 0 ∧ dx (dx (box p a b c)) u = 0 ∧ dx (ds (box p a b c)) u = 0 := by
  have hf := window_smooth p a 1
  have hg := window_smooth 0 b c
  obtain ⟨h₁,h₂⟩ := window_flat h
  simp only [box,rect_x hf hg,rect_s hf hg,rect_x (d_inf hf) hg,rect_x hf (d_inf hg),
    rect,h₁,h₂,zero_mul,and_self]

#print axioms box_b
#print axioms jet_sub_right
end Curtain
end Split509.Weak
