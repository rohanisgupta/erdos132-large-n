import Erdos132.Height

namespace Erdos132
open Finset
open scoped Pointwise
noncomputable section
open Classical

private def shorter (h : Circle → ℝ) (A : Finset Circle) (a b : Circle) : Set Circle :=
  (fun x => x/a) '' {x | x ∈ A ∧ |h x-h a| < |h b-h a|}

private def needed (h : Circle → ℝ) (A : Finset Circle) (a b : Circle) : Prop :=
  b/a ∉ roots (Subgroup.closure (shorter h A a b))

/-- In a given fibre of the product map, two pairs with the same orientation
have the same projected endpoints. The smaller interval would otherwise put
both of its endpoints strictly inside the larger one. -/
private theorem edge_unique {h : Circle → ℝ} (hm : ∀ x y, h (x*y)=h x+h y)
    {A : Finset Circle} {a b c d : Circle} (ha : a ∈ A) (hb : b ∈ A)
    (hc : c ∈ A) (hd : d ∈ A) (same : a*b=c*d)
    (dir : (h a ≤ h b) ↔ (h c ≤ h d))
    (e : needed h A a b) (f : needed h A c d) : h b=h d := by
  have sum : h a+h b=h c+h d := (hm a b).symm.trans ((congrArg h same).trans (hm c d))
  have outward {v w x y : Circle} (hx : x ∈ A) (hy : y ∈ A) (he : v*w=x*y)
      (hn : needed h A v w) (h1 : |h x-h v| < |h w-h v|) (h2 : |h y-h v| < |h w-h v|) : False := by
    apply hn
    apply le_roots
    have m {z : Circle} (hz : z ∈ A) (lt : |h z-h v| < |h w-h v|) :
        z/v ∈ Subgroup.closure (shorter h A v w) := Subgroup.subset_closure ⟨z,⟨hz,lt⟩,rfl⟩
    have H := (Subgroup.closure (shorter h A v w)).mul_mem (m hx h1) (m hy h2)
    rw [div_mul_div_comm,←he] at H
    rwa [mul_div_mul_comm,div_self',one_mul] at H
  rcases lt_trichotomy (h b) (h d) with lt|eq|gt
  · by_cases hpos : h a≤h b
    · have hp := dir.mp hpos
      exact (outward ha hb same.symm f (by rw [abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)]; linarith)
        (by rw [abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)]; linarith)).elim
    · have hp : ¬h c≤h d := fun he => hpos (dir.mpr he)
      exact (outward hc hd same e (by rw [abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)]; linarith)
        (by rw [abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)]; linarith)).elim
  · exact eq
  · by_cases hpos : h a≤h b
    · have hp := dir.mp hpos
      exact (outward hc hd same e (by rw [abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)]; linarith)
        (by rw [abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)]; linarith)).elim
    · have hp : ¬h c≤h d := fun he => hpos (dir.mpr he)
      exact (outward ha hb same.symm f (by rw [abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)]; linarith)
        (by rw [abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)]; linarith)).elim

private theorem spanning_edges (h : Circle → ℝ)
    (tors : ∀ x y, h x=h y → ∃ j : ℕ, 0<j ∧ (x/y)^j=1)
    (A R : Finset Circle) (rep : ∀ x ∈ A, ∃ y ∈ R, h y=h x) (a : Circle) :
    let E := R.filter (needed h A a)
    let U := E.image (fun y => y/a)
    ∀ b ∈ A, inHull U (b/a) := by
  intro E U
  let K := roots (Subgroup.closure (U:Set Circle))
  let bad := A.filter fun b => b/a ∉ K
  intro b hb
  apply Classical.byContradiction
  intro hn
  have ne : bad.Nonempty := ⟨b,mem_filter.mpr ⟨hb,hn⟩⟩
  obtain ⟨x,hx,hmin⟩ := exists_min_image bad (fun x => |h x-h a|) ne
  obtain ⟨hxA,hxK⟩ := mem_filter.mp hx
  obtain ⟨y,hy,hyx⟩ := rep x hxA
  have root : x/y ∈ K := by
    obtain ⟨j,hj,pow⟩ := tors x y hyx.symm
    exact ⟨j,hj,by rw [pow]; exact Subgroup.one_mem _⟩
  have hyK : y/a ∉ K := by
    intro hyn
    exact hxK (by simpa using K.mul_mem root hyn)
  have cut : shorter h A a y ⊆ K := by
    rintro z ⟨t,⟨ht,hlt⟩,rfl⟩
    apply Classical.byContradiction
    intro hnot
    have hh := hmin t (mem_filter.mpr ⟨ht,hnot⟩)
    rw [hyx] at hlt
    linarith
  have need : needed h A a y := fun hh => hyK (roots_le_roots ((Subgroup.closure_le K).mpr cut) hh)
  have memb : y/a ∈ U := mem_image_of_mem _ (mem_filter.mpr ⟨hy,need⟩)
  exact hyK (le_roots _ (Subgroup.subset_closure memb))

/-- §4, rank from small differences, using an ordered projection of the phases
modulo torsion. Counting indispensable directions directly gives the same
bound without formalizing a triangulation. -/
theorem small_differences (A : Finset Circle) (κ : ℕ) (hA : A.Nonempty)
    (hd : (A/A).card ≤ κ*A.card) :
    ∃ U : Finset Circle, U.card ≤ 2*κ^2 ∧ ∀ a ∈ A, ∀ b ∈ A, inHull U (a/b) := by
  obtain ⟨h,hm,ht⟩ := exists_height
  choose! representative member value using (fun t (ht : t ∈ A.image h) => mem_image.mp ht)
  let R := (A.image h).image representative
  have repA : R ⊆ A := by
    intro x hx; obtain ⟨t,ht,rfl⟩ := mem_image.mp hx; exact member t ht
  have reps (x) (hx : x ∈ A) : ∃ y ∈ R, h y=h x := by
    have hx' := mem_image_of_mem h hx
    exact ⟨_,mem_image_of_mem representative hx',value _ hx'⟩
  have unique : Set.InjOn h R := by
    intro x hx y hy he
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
    rw [value t ht,value u hu] at he
    rw [he]
  let E := fun a => R.filter (needed h A a)
  let I := (A ×ˢ R).filter fun p => needed h A p.1 p.2
  let f := fun p : Circle × Circle => (p.1*p.2,decide (h p.1≤h p.2))
  have count : I.card ≤ (A*A).card*2 := by
    have mapp : ∀ p ∈ I, f p ∈ (A*A) ×ˢ (univ : Finset Bool) := by
      intro p hp
      obtain ⟨h1,h2⟩ := mem_product.mp (mem_filter.mp hp).1
      exact mem_product.mpr ⟨mul_mem_mul h1 (repA h2),mem_univ _⟩
    have inj : Set.InjOn f I := by
      rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd he
      obtain ⟨hp,e⟩ := mem_filter.mp hab
      obtain ⟨hq,f'⟩ := mem_filter.mp hcd
      obtain ⟨ha,hb⟩ := mem_product.mp hp
      obtain ⟨hc,hd⟩ := mem_product.mp hq
      have same : a*b=c*d := congrArg Prod.fst he
      have dir : decide (h a≤h b)=decide (h c≤h d) := congrArg Prod.snd he
      obtain rfl : b=d := unique hb hd (edge_unique hm ha (repA hb) hc (repA hd) same
        (by simpa using dir) e f')
      exact Prod.ext (mul_right_cancel same) rfl
    simpa using card_le_card_of_injOn f mapp inj
  have rows : I.card=∑ a ∈ A, (E a).card := by
    simp only [I,E,card_eq_sum_ones,sum_filter,sum_product]
  obtain ⟨a,ha,least⟩ := exists_min_image A (fun a => (E a).card) hA
  have avg := sum_floor A _ _ least
  rw [←rows] at avg
  have pl := pluennecke_ruzsa_inequality_pow_div hA A 2
  have hpos : (0:ℚ≥0)<A.card := by exact_mod_cast card_pos.mpr hA
  have ratio : ((A/A).card : ℚ≥0)/A.card ≤ κ := (div_le_iff₀ hpos).mpr (by exact_mod_cast hd)
  have bound : (A*A).card ≤ κ^2*A.card := by
    have bnd := pl.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ratio 2) (by positivity))
    rw [pow_two A] at bnd
    exact_mod_cast bnd
  let U := (E a).image (fun y => y/a)
  have small : (E a).card ≤ 2*κ^2 := by
    apply Nat.le_of_mul_le_mul_right (c:=A.card) _ (card_pos.mpr hA)
    nlinarith only [avg,count,bound]
  have sp := spanning_edges h ht A R reps a
  refine ⟨U,card_image_le.trans small,?_⟩
  intro x hx y hy
  have h1 : x/a ∈ roots (Subgroup.closure (U:Set Circle)) := sp x hx
  have h2 : y/a ∈ roots (Subgroup.closure (U:Set Circle)) := sp y hy
  simpa only [div_div_div_cancel_right] using (roots (Subgroup.closure (U:Set Circle))).div_mem h1 h2

end
end Erdos132
