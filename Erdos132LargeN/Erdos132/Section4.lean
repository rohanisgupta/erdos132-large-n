import Erdos132.CirclePacking
import Erdos132.Section7

namespace Erdos132
open Finset
noncomputable section
open Classical

/-- Uniform §4 bound on the entire ambient circle. The cutoff depends only on
the desired reciprocal density and the unit-equation bound. -/
theorem circle_occupancy (O : Outside) (k : ℕ) (hk : 0<k) (X : Finset ℂ)
    (fail : FailureCounts X) (big : circleCutoff O k ≤ X.card) (o : ℂ) (R : ℝ) (pos : 0<R) :
    k*(X.filter (fun p => dist p o=R)).card ≤ X.card := by
  let Q := X.filter fun p => dist p o=R
  by_cases h : Q.Nonempty
  · obtain ⟨a,ha⟩ := h
    have haR := (mem_filter.mp ha).2
    let u := a-o
    have un : ‖u‖=R := haR
    have nz : u≠0 := norm_pos_iff.mp (by rwa [un])
    let f := fun p : ℂ => (p-o)/u
    have inj : Function.Injective f := fun x y h => sub_left_injective (div_left_inj' nz |>.mp h)
    let Y := X.image f
    have scale (x y : ℂ) : sqDist (f x) (f y)=(‖u‖^2)⁻¹*sqDist x y := by
      simp only [sqDist,f,dist_eq_norm,←sub_div,sub_sub_sub_cancel_right,norm_div]
      ring
    have fy := counts_similarity fail f _ (by positivity) inj scale
    have cy : Y.card=X.card := card_image_of_injective X inj
    have base : (1:ℂ) ∈ unitRim Y := by
      apply mem_filter.mpr
      exact ⟨mem_image.mpr ⟨a,(mem_filter.mp ha).1,div_self nz⟩,norm_one⟩
    have cnt := normalized_occupancy O k hk Y fy (cy ▸ big) base
    have sub : Q.image f ⊆ unitRim Y := by
      intro y hy
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
      obtain ⟨hm,hr⟩ := mem_filter.mp hp
      apply mem_filter.mpr
      exact ⟨mem_image_of_mem f hm,by simp [f,norm_div,show ‖p-o‖=R from hr,un,pos.ne']⟩
    have cq := card_le_card sub
    rw [card_image_of_injective Q inj] at cq
    exact ((Nat.mul_le_mul_left k cq).trans cnt).trans_eq cy
  · rw [not_nonempty_iff_eq_empty] at h
    change k*Q.card ≤ _
    simp [h]

/-- Specialization of the ambient bound to the selected sequence. This also
handles nonpositive real labels, whose fibres are empty. -/
theorem radial_occupancy (O : Outside) {k : ℕ} (hk : 0<k) {X : Finset ℂ}
    (fail : FailureCounts X) (big : circleCutoff O k ≤ X.card)
    {P : ℕ → ℂ} {ell n s density : ℕ} (Y : OrderedRadii P ell n s density)
    (ambient : ∀ i<ell, P i ∈ X) (inj : Set.InjOn P (range ell : Finset ℕ)) (a : ℝ) :
    k*((range Y.L).filter (Y.R · = a)).card ≤ X.card := by
  let I := (range Y.L).filter (Y.R · = a)
  by_cases ne : I.Nonempty
  · obtain ⟨i,hi⟩ := ne
    obtain ⟨hi,hr⟩ := mem_filter.mp hi
    have pos := (Y.points.1 i (mem_range.mp hi)).trans_eq hr
    have sub : I.card ≤ (X.filter (fun p => dist p Y.o=a)).card := by
      apply card_le_card_of_injOn (fun i => P (Y.idx i))
      · intro i hi
        obtain ⟨hi,hr⟩ := mem_filter.mp hi
        have inside := Y.inside i (mem_range.mp hi)
        refine mem_filter.mpr ⟨ambient _ inside,?_⟩
        rw [Y.polar i (mem_range.mp hi),dist_eq_norm,add_sub_cancel_left,norm_mul,Circle.norm_coe,mul_one,
          Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Y.points.1 i (mem_range.mp hi)),hr]
      · intro i hi j hj he
        obtain ⟨hi,_⟩ := mem_filter.mp hi
        obtain ⟨hj,_⟩ := mem_filter.mp hj
        exact Y.ordered.injOn hi hj (inj (mem_range.mpr (Y.inside i (mem_range.mp hi)))
          (mem_range.mpr (Y.inside j (mem_range.mp hj))) he)
    exact (Nat.mul_le_mul_left k sub).trans (circle_occupancy O k hk X fail big Y.o a pos)
  · rw [not_nonempty_iff_eq_empty] at ne
    change k*I.card ≤ _
    simp [ne]

end
end Erdos132
