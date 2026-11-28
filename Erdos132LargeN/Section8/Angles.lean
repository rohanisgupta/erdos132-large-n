import Section8.Counting

namespace Erdos132
open Finset
open scoped Pointwise
noncomputable section
open Classical

structure Rim (H : EarlierSections) (I : Finset ℕ) (a : ℝ) : Prop where
  nonempty : I.Nonempty
  valid : I ⊆ range H.L
  radius : ∀ i ∈ I, H.R i = a

def Ranked (H : EarlierSections) (I : Finset ℕ) : Prop :=
  ∃ U : Finset Circle, U.card ≤ H.r ∧ ∀ i ∈ I, ∀ j ∈ I, inHull U (H.z i / H.z j)

theorem Rim.pos {H I a} (h : Rim H I a) : 0 < a := by
  obtain ⟨i,hi⟩ := h.nonempty
  rw [← h.radius i hi]
  exact H.points.1 _ (mem_range.mp (h.valid hi))

theorem Rim.phases {H I a} (h : Rim H I a) : (I.image H.z).card = I.card :=
  card_image_of_injOn fun _ hi _ hj he => H.points.2 (h.valid hi) (h.valid hj)
    (Prod.ext ((h.radius _ hi).trans (h.radius _ hj).symm) he)

private theorem re_pair {u v : Circle} (h : (u:ℂ).re = (v:ℂ).re) : u=v ∨ u=v⁻¹ := by
  have hu := Circle.normSq_coe u
  have hv := Circle.normSq_coe v
  simp only [Complex.normSq_apply] at hu hv
  have hh : (u:ℂ).im^2 = (v:ℂ).im^2 := by rw [h] at hu; nlinarith only [hu,hv]
  rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hh) with hp | hn
  · exact Or.inl (Circle.ext (Complex.ext h hp))
  · apply Or.inr
    apply Circle.ext
    rw [Circle.coe_inv_eq_conj]
    exact Complex.ext h hn

/-- On positive radii each distance label admits at most two relative phases. -/
theorem phase_card_le_twice_image (a b : ℝ) (ha : 0<a) (hb : 0<b) (A : Finset Circle) :
    A.card ≤ (A.image (table a b)).card*2 := by
  apply fiber_bound
  intro t ht
  obtain ⟨v,_,rfl⟩ := mem_image.mp ht
  have sub : A.filter (table a b · = table a b v) ⊆ {v,v⁻¹} := by
    intro u hu
    have he := (mem_filter.mp hu).2
    simp only [table] at he
    have prod : (2*a*b)*((u:ℂ).re-(v:ℂ).re) = 0 := by linarith
    have hz : 2*a*b ≠ 0 := by positivity
    have := re_pair (sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left hz))
    simpa using this
  exact (card_le_card sub).trans card_le_two

theorem angle_image {H I J a b} (hi : Rim H I a) (hj : Rim H J b) :
    ((I.image H.z / J.image H.z).image (table a b)) = palette H.R H.z I J := by
  ext t
  constructor
  · intro ht
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
    obtain ⟨v,hv,w,hw,rfl⟩ := Finset.mem_div.mp hu
    obtain ⟨i,him,rfl⟩ := mem_image.mp hv
    obtain ⟨j,hjm,rfl⟩ := mem_image.mp hw
    exact mem_image.mpr ⟨(i,j),mem_product.mpr ⟨him,hjm⟩,by simp [hi.radius i him,hj.radius j hjm]⟩
  · intro ht
    obtain ⟨⟨i,j⟩,hm,rfl⟩ := mem_image.mp ht
    obtain ⟨h1,h2⟩ := mem_product.mp hm
    refine mem_image.mpr ⟨H.z i/H.z j, Finset.mem_div.mpr
      ⟨_, mem_image_of_mem _ h1, _, mem_image_of_mem _ h2, rfl⟩, ?_⟩
    simp [hi.radius i h1,hj.radius j h2]

theorem quotient_bound {H I J a b} (hi : Rim H I a) (hj : Rim H J b) :
    (I.image H.z / J.image H.z).card ≤ (palette H.R H.z I J).card*2 := by
  have h := phase_card_le_twice_image _ _ hi.pos hj.pos (I.image H.z / J.image H.z)
  rwa [angle_image hi hj] at h

theorem palette_left {H I J a b} (hi : Rim H I a) (hj : Rim H J b) :
    I.card ≤ (palette H.R H.z I J).card*2 := by
  obtain ⟨j,hm⟩ := hj.nonempty
  rw [← hi.phases]
  apply le_trans _ (quotient_bound hi hj)
  apply card_le_card_of_injOn (fun v => v/H.z j)
  · exact fun v hv => Finset.mem_div.mpr ⟨_,hv,_,mem_image_of_mem _ hm,rfl⟩
  · intro x _ y _ h; exact div_left_inj.mp h

theorem palette_right {H I J a b} (hi : Rim H I a) (hj : Rim H J b) :
    J.card ≤ (palette H.R H.z I J).card*2 := by
  obtain ⟨i,hm⟩ := hi.nonempty
  rw [← hj.phases]
  apply le_trans _ (quotient_bound hi hj)
  apply card_le_card_of_injOn (fun v => H.z i/v)
  · exact fun v hv => Finset.mem_div.mpr ⟨_,mem_image_of_mem _ hm,_,hv,rfl⟩
  · intro x _ y _ h; exact div_right_inj.mp h

theorem palette_swap {H : EarlierSections} {I J : Finset ℕ} :
    palette H.R H.z J I = palette H.R H.z I J := by
  have incl (A B : Finset ℕ) : palette H.R H.z A B ⊆ palette H.R H.z B A := by
    intro t ht
    obtain ⟨⟨i,j⟩,hm,rfl⟩ := mem_image.mp ht
    refine mem_image.mpr ⟨(j,i),mem_product.mpr ⟨(mem_product.mp hm).2,(mem_product.mp hm).1⟩,?_⟩
    have he : H.z j/H.z i = (H.z i/H.z j)⁻¹ := by simp
    dsimp
    simp only [table,he,Circle.coe_inv_eq_conj,Complex.conj_re]
    ring
  exact Subset.antisymm (incl _ _) (incl _ _)

/-- Section 8's angular rank estimate, derived from the earlier small-difference
theorem only after bounding the angle quotients by the good pair's palette. -/
theorem angularRank {H I J a b w} (hi : Rim H I a) (hj : Rim H J b)
    (di : w ≤ H.D*I.card) (dj : w ≤ H.D*J.card)
    (good : (palette H.R H.z I J).card ≤ H.K*w) : Ranked H I := by
  let A := I.image H.z
  let B := J.image H.z
  have qi : (A/B).card ≤ 2*(H.K*w) := (quotient_bound hi hj).trans (by omega)
  have tr := ruzsa_triangle_inequality_div_div_div A B A
  have hp := Nat.mul_le_mul qi qi
  have dic : w ≤ H.D*A.card := hi.phases.symm ▸ di
  have djc : w ≤ H.D*B.card := hj.phases.symm ▸ dj
  have hab := Nat.mul_le_mul dic djc
  have hp' := Nat.mul_le_mul_left ((2*H.K)^2) hab
  have dA : (A/A).card ≤ (2*H.K*H.D)^2*A.card := by
    apply Nat.le_of_mul_le_mul_right (c := B.card) _ (card_pos.mpr (hj.nonempty.image _))
    nlinarith only [tr,hp,hp']
  obtain ⟨U,hU,hu⟩ := H.smallDiff A _ (hi.nonempty.image _) dA
  exact ⟨U,hU.trans H.constants.2.2.2.2.2,fun i him j hjm =>
    hu _ (mem_image_of_mem _ him) _ (mem_image_of_mem _ hjm)⟩

end
end Erdos132
