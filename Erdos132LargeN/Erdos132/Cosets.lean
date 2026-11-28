import Erdos132.Squared

namespace Erdos132
open Finset
open scoped Pointwise ComplexConjugate
noncomputable section
open Classical

def inCoset (U : Finset Circle) (h x : ℂ) :=
  ∃ g : Circle, inHull U g ∧ x=h*(g:ℂ)
def listed (U : Finset Circle) (A : ℝ) (u : ℂ) (t : ℝ) :=
  ∃ g : Circle, inHull U g ∧ t=A-2*(u*(g:ℂ)).re

theorem listed_count (O : Outside) {U : Finset Circle} {r : ℕ} (rank : U.card≤r) (T : Finset ℝ)
    {A B : ℝ} {u v : ℂ} (hu : u≠0) (hv : v≠0) (diff : A=B → ‖u‖≠‖v‖)
    (rows : ∀ t ∈ T, listed U A u t ∧ listed U B v t) : T.card ≤ overlapBound O r := by
  choose! z hz right using fun t ht => (rows t ht).1
  choose! w hw left using fun t ht => (rows t ht).2
  apply real_table_overlap O rank T A B (-u) v (neg_ne_zero.mpr hu) hv (by simpa using diff)
    z w (fun t ht => ⟨hz t ht,hw t ht⟩) _ left
  intro t ht
  apply (right t ht).trans
  rw [neg_mul,Complex.neg_re]; ring

theorem pinned_listed {U : Finset Circle} {h x : ℂ} (p : ℂ) (hx : inCoset U h x) :
    listed U (‖p‖^2+‖h‖^2) (conj p*h) (sqDist p x) := by
  obtain ⟨g,hg,rfl⟩ := hx
  exact ⟨g,hg,by simp [sq_formula,mul_assoc]⟩

theorem chord_listed {U : Finset Circle} {Q : Finset ℂ} (unit : ∀ x ∈ Q, ‖x‖=1)
    (hull : ∀ x ∈ Q, inHull U (phase x)) {t} (ht : t ∈ sqLengths Q Q) : listed U 2 1 t := by
  obtain ⟨⟨x,y⟩,hp,rfl⟩ := mem_image.mp ht
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  let g := phase y/phase x
  have h : g ∈ roots (Subgroup.closure (U:Set Circle)) :=
    (roots _).div_mem (show phase y ∈ roots _ from hull y hy) (show phase x ∈ roots _ from hull x hx)
  refine ⟨g,h,?_⟩
  simp [g,sq_formula,unit x hx,unit y hy,div_eq_mul_inv,Circle.coe_inv_eq_conj,phase_eq (unit x hx),
    phase_eq (unit y hy),mul_comm,Complex.normSq_eq_norm_sq,unit x hx]; ring

/-- For a fixed noncentral observer off the unit circle, the distances to one
coset can contain only boundedly many unit-circle chord labels. -/
theorem coset_neighbours (O : Outside) {U : Finset Circle} {r : ℕ} (rank : U.card ≤ r)
    (S Q : Finset ℂ) (unit : ∀ x ∈ Q, ‖x‖=1) (hull : ∀ x ∈ Q, inHull U (phase x))
    (p h : ℂ) (hp : p≠0) (offC : ‖p‖≠1) (hh : h≠0)
    (pts : ∀ x ∈ S, inCoset U h x ∧ sqDist p x ∈ sqLengths Q Q) :
    S.card ≤ 2*overlapBound O r := by
  have rad : ∀ x ∈ S, ‖x‖=‖h‖ := by
    intro x hx; obtain ⟨g,_,rfl⟩ := (pts x hx).1; simp
  have pin := circle_pins S _ rad p hp
  have diff : ‖p‖^2+‖h‖^2=2 → ‖conj p*h‖≠‖(1:ℂ)‖ := by
    intro sum prod
    simp at prod
    have eq : ‖p‖=‖h‖ := by nlinarith only [sum,prod,sq_nonneg (‖p‖-‖h‖)]
    apply offC
    rw [←eq] at prod
    nlinarith [norm_nonneg p]
  have card := listed_count O rank (pinned S p) (mul_ne_zero (by simpa using hp) hh) one_ne_zero diff
    (by intro t ht
        obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
        exact ⟨pinned_listed p (pts x hx).1,chord_listed unit hull (pts x hx).2⟩)
  omega

/-- Equal-radius observers sharing a marked distance differ by multiplication
by a group phase, possibly after complex conjugation. -/
theorem equal_pins {U : Finset Circle} {Q : Finset ℂ} (unit : ∀ x ∈ Q, ‖x‖=1)
    (hull : ∀ x ∈ Q, inHull U (phase x)) {p h : ℂ} (rad : ‖p‖=‖h‖)
    {t} (hp : t ∈ pinned Q p) (hh : t ∈ pinned Q h) : inCoset U h p ∨ inCoset U (conj h) p := by
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hp
  obtain ⟨z,hz,eq⟩ := mem_image.mp hh
  rw [sq_formula,sq_formula,unit w hw,unit z hz,rad] at eq
  have re : (conj h*z).re=(conj p*w).re := by linarith
  have norm : ‖conj h*z‖=‖conj p*w‖ := by simp [unit w hw,unit z hz,rad]
  let K := roots (Subgroup.closure (U:Set Circle))
  have hwK : phase w ∈ K := hull w hw
  have hzK : phase z ∈ K := hull z hz
  have wc := phase_eq (unit w hw)
  have zc := phase_eq (unit z hz)
  have inv (x : ℂ) (hh : ‖x‖=1) : conj x=x⁻¹ := by
    have he := Circle.coe_inv_eq_conj (phase x)
    simpa [phase_eq hh] using he.symm
  have wn : w≠0 := by intro he; simp [he] at hwK; have := unit w hw; simp [he] at this
  have zn : z≠0 := by intro he; have := unit z hz; simp [he] at this
  rcases same_re re norm with he|he
  · apply Or.inl
    refine ⟨phase w/phase z,K.div_mem hwK hzK,?_⟩
    have hc := congrArg (conj : ℂ → ℂ) he
    simp only [map_mul,starRingEnd_self_apply,inv _ (unit z hz),inv _ (unit w hw)] at hc
    simp only [Circle.coe_div,wc,zc]
    field_simp [wn,zn] at hc ⊢
    linear_combination -hc
  · apply Or.inr
    refine ⟨phase z*phase w,K.mul_mem hzK hwK,?_⟩
    simp only [map_mul,starRingEnd_self_apply,inv _ (unit w hw)] at he
    simp only [Circle.coe_mul,zc,wc]
    field_simp [wn] at he
    linear_combination -he

def compatible (Q : Finset ℂ) (x y : ℂ) : Prop :=
  ‖x‖≠‖y‖ ∨ Disjoint (pinned Q x) (pinned Q y)

theorem pinned_overlap (O : Outside) {U : Finset Circle} {r : ℕ} (rank : U.card ≤ r)
    {Q : Finset ℂ} (unit : ∀ x ∈ Q, ‖x‖=1) (hull : ∀ x ∈ Q, inHull U (phase x))
    {x y : ℂ} (hx : x≠0) (hy : y≠0) (ok : compatible Q x y) :
    (pinned Q x ∩ pinned Q y).card ≤ overlapBound O r := by
  rcases ok with hn|dis
  · have ls (p : ℂ) {t : ℝ} (ht : t ∈ pinned Q p) : listed U (‖p‖^2+1) (conj p) t := by
      obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
      exact ⟨phase z,hull z hz,by simp [sq_formula,unit z hz,phase_eq (unit z hz)]⟩
    apply listed_count O rank _ (A:=‖x‖^2+1) (B:=‖y‖^2+1) (by simpa using hx : conj x ≠ 0) (by simpa using hy : conj y ≠ 0)
    · intro eq; exfalso; apply hn; nlinarith [norm_nonneg x,norm_nonneg y]
    · intro t ht; exact ⟨ls x (mem_inter.mp ht).1,ls y (mem_inter.mp ht).2⟩
  · rw [disjoint_iff_inter_eq_empty.mp dis]; simp

end
end Erdos132
