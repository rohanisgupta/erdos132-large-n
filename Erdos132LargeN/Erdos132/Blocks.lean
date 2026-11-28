import Erdos132.SmallProducts

namespace Erdos132
open Finset Motion
open scoped Pointwise
noncomputable section
open Classical

def blockPairs {α : Type*} (I : Finset α) (P : α → α → Prop) :=
  (I ×ˢ I).filter fun p => P p.1 p.2

@[simp] theorem mem_blockPairs {α : Type*} {I : Finset α} {P : α → α → Prop} {q : α × α} :
    q ∈ blockPairs I P ↔ q ∈ I ×ˢ I ∧ P q.1 q.2 := mem_filter

theorem rows_count {α : Type*} (I : Finset α) (P : α → α → Prop) :
    (blockPairs I P).card = ∑ x ∈ I, (I.filter (P x)).card := by
  simp only [blockPairs,card_eq_sum_ones,sum_filter,sum_product]

theorem cols_count {α : Type*} (I : Finset α) (P : α → α → Prop) :
    (blockPairs I P).card = ∑ y ∈ I, (I.filter (fun x => P x y)).card := by
  rw [rows_count]
  simp only [card_eq_sum_ones,sum_filter]
  rw [sum_comm]

/-- A row of a finite relation attains at most the average row length. -/
theorem thin_row {α : Type*} {I : Finset α} (hn : I.Nonempty) (P : α → α → Prop) :
    ∃ x ∈ I, I.card * (I.filter (P x)).card ≤ (blockPairs I P).card := by
  obtain ⟨x,hx,hmin⟩ := exists_min_image I (fun i => (I.filter (P i)).card) hn
  exact ⟨x,hx,(sum_floor _ _ _ hmin).trans_eq (rows_count I P).symm⟩

theorem few_missing {α : Type*} [DecidableEq α] (I : Finset α) (P : α → α → Prop) :
    (I.filter (fun i => ∀ j ∈ I, P i j)).card * I.card ≤ (blockPairs I P).card := by
  let M := I.filter fun i => ∀ j ∈ I, P i j
  have sub : M ×ˢ I ⊆ blockPairs I P := by
    intro e he
    obtain ⟨hi,hj⟩ := mem_product.mp he
    obtain ⟨h1,h2⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_product.mpr ⟨h1,hj⟩, h2 _ hj⟩
  simpa [M] using card_le_card sub

theorem act_collision {u v : Motion} (hne : u ≠ v) {p q : ℂ}
    (h : u.act p = v.act p) (j : u.act q = v.act q) : p=q := by
  dsimp [act] at h j
  have hp : ((u.rot:ℂ)-(v.rot:ℂ))*(p-q)=0 := by linear_combination h-j
  rcases mul_eq_zero.mp hp with he|he
  · have hr := sub_eq_zero.mp he
    exact False.elim (hne (Motion.ext' (Circle.ext hr) (by rw [hr] at h; exact add_left_cancel h)))
  · exact sub_eq_zero.mp he

/-- The bisector count of §3 pays twice per column, apart from the one column
where the motions can have the same image. -/
theorem collision_count (I : Finset ℕ) (p : ℕ → ℂ) (M : Finset Motion)
    (hinj : Set.InjOn p I)
    (bis : ∀ a b : ℂ, a ≠ b → (I.filter (fun i => dist (p i) a=dist (p i) b)).card ≤ 2) :
    (blockPairs I (fun i j => ¬Set.InjOn (fun f : Motion => dist (p i) (f.act (p j))) M)).card
      ≤ M.card^2*(3*I.card) := by
  let eqs := fun (e : Motion × Motion) => blockPairs I fun i j =>
    e.1 ≠ e.2 ∧ dist (p i) (e.1.act (p j)) = dist (p i) (e.2.act (p j))
  have sub : blockPairs I (fun i j => ¬Set.InjOn (fun f : Motion => dist (p i) (f.act (p j))) M)
      ⊆ (M ×ˢ M).biUnion eqs := by
    intro q hq
    obtain ⟨hq1,hq2⟩ := mem_blockPairs.mp hq
    simp only [Set.InjOn,not_forall] at hq2
    push_neg at hq2
    obtain ⟨a,ha,b,hb,he,hn⟩ := hq2
    exact mem_biUnion.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,mem_blockPairs.mpr ⟨hq1,hn,he⟩⟩
  have cap (e : Motion × Motion) : (eqs e).card ≤ 3*I.card := by
    by_cases hn : e.1=e.2
    · simp [eqs,blockPairs,hn]
    let E := I.filter fun j => e.1.act (p j)=e.2.act (p j)
    have one : E.card ≤ 1 := card_le_one.mpr (by
      intro x hx y hy
      obtain ⟨hx,he⟩ := mem_filter.mp hx
      obtain ⟨hy,hf⟩ := mem_filter.mp hy
      exact hinj hx hy (act_collision hn he hf))
    rw [show eqs e = blockPairs I _ from rfl,cols_count]
    calc
      _ ≤ ∑ j ∈ I, ((if j ∈ E then I.card else 0) + 2) := by
        apply sum_le_sum
        intro j hj
        by_cases h : j ∈ E
        · simp only [if_pos h]
          apply le_trans _ (Nat.le_add_right I.card 2)
          exact @Finset.card_filter_le ℕ I _ (fun _ => Classical.propDecidable _)
        · simp only [if_neg h,zero_add]
          simpa [hn] using bis (e.1.act (p j)) (e.2.act (p j)) (fun he => h (mem_filter.mpr ⟨hj,he⟩))
      _ ≤ _ := by
        rw [sum_add_distrib,sum_ite_mem,inter_eq_right.mpr (show E ⊆ I from filter_subset ..)]
        simp only [sum_const,Nat.nsmul_eq_mul]
        nlinarith only [Nat.mul_le_mul_right I.card one]
  exact (card_le_card sub).trans (card_biUnion_le.trans ((sum_cap _ _ _ (fun e _ => cap e)).trans_eq
    (by rw [card_product,pow_two])))

/-- When the distance map is injective on all relative motions, the number of
relative motions is bounded by the number of cross-distances. -/
theorem relative_count {S T M : Finset Motion} (hS : S ⊆ M) (hT : T ⊆ M)
    (a b : ℂ) (A B : Finset ℂ) (hA : ∀ g ∈ S, g.act a ∈ A)
    (hB : ∀ g ∈ T, g.act b ∈ B)
    (hinj : Set.InjOn (fun f : Motion => dist a (f.act b)) (M⁻¹*M : Finset Motion)) :
    (S⁻¹*T).card ≤ (lengths A B).card := by
  let f := fun g : Motion => dist a (g.act b)
  apply card_le_card_of_injOn f
  · intro g hg
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_mul.mp hg
    obtain ⟨u,hmem,he⟩ := Finset.mem_inv.mp hu
    subst he
    apply mem_image.mpr
    refine ⟨(u.act a,v.act b),mem_product.mpr ⟨hA _ hmem,hB _ hv⟩,?_⟩
    change dist (u.act a) (v.act b) = dist a ((u⁻¹*v).act b)
    rw [←dist_act u a ((u⁻¹*v).act b),act_mul,act_act_inv]
  · apply hinj.mono
    exact_mod_cast mul_subset_mul (inv_subset_inv hS) hT

end
end Erdos132
