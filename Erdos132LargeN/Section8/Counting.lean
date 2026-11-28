import Section8.Statement

namespace Erdos132
open Finset
noncomputable section
open Classical

theorem sum_cap {α : Type*} (s : Finset α) (f : α → ℕ) (c : ℕ)
    (h : ∀ a ∈ s, f a ≤ c) : ∑ a ∈ s, f a ≤ s.card*c := by
  simpa using sum_le_sum h

theorem sum_floor {α : Type*} (s : Finset α) (f : α → ℕ) (c : ℕ)
    (h : ∀ a ∈ s, c ≤ f a) : s.card*c ≤ ∑ a ∈ s, f a := by
  simpa using sum_le_sum h

/-- Count a nonnegative weight with a finite cover of bounded multiplicity. -/
theorem weighted_cover {α β : Type*} (I : Finset α) (V : Finset β)
    (f : α → Finset β) (wt : β → ℕ) (k : ℕ)
    (sub : ∀ i ∈ I, f i ⊆ V)
    (mult : ∀ p ∈ V, (I.filter (p ∈ f ·)).card ≤ k) :
    ∑ i ∈ I, ∑ p ∈ f i, wt p ≤ k * ∑ p ∈ V, wt p := by
  classical
  calc
    _ = ∑ i ∈ I, ∑ p ∈ V, if p ∈ f i then wt p else 0 := by
      apply sum_congr rfl
      intro i hi
      rw [sum_ite_mem, inter_eq_right.mpr (sub i hi)]
    _ = ∑ p ∈ V, ∑ i ∈ I, if p ∈ f i then wt p else 0 := sum_comm
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro p hp
      rw [← sum_filter, sum_const, Nat.nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ (mult p hp)

theorem fiber_bound {α β : Type*} [DecidableEq β] (A : Finset α) (f : α → β) (k : ℕ)
    (h : ∀ v ∈ A.image f, (A.filter (f · = v)).card ≤ k) :
    A.card ≤ (A.image f).card*k := by
  calc
    _ = _ := card_eq_sum_card_image f A
    _ ≤ _ := sum_cap _ _ _ h

/-- Sum of finite table sizes, charging every repeated label to a pairwise overlap. -/
theorem overlap_sum {α β : Type*} [DecidableEq β] (I : Finset α) (T : α → Finset β)
    (B : ℕ) (sep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (T i ∩ T j).card ≤ B) :
    ∑ i ∈ I, (T i).card ≤ (I.biUnion T).card + I.card^2*B := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
    have subsetI : I ⊆ insert a I := subset_insert _ _
    have prev := ih (fun i hi j hj => sep i (subsetI hi) j (subsetI hj))
    have pairBound : ((I.biUnion T) ∩ T a).card ≤ I.card*B := by
      rw [biUnion_inter]
      exact card_biUnion_le.trans (sum_cap _ _ _ (fun i hi =>
        sep i (subsetI hi) a (mem_insert_self ..) (fun he => ha (he ▸ hi))))
    have count := card_union_add_card_inter (I.biUnion T) (T a)
    rw [sum_insert ha, biUnion_insert, union_comm, card_insert_of_not_mem ha]
    nlinarith [Nat.zero_le (I.card*B)]

theorem overlap_in {α β : Type*} [DecidableEq β] (I : Finset α) (T : α → Finset β)
    (V : Finset β) (B : ℕ) (sub : ∀ i ∈ I, T i ⊆ V)
    (sep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (T i ∩ T j).card ≤ B) :
    ∑ i ∈ I, (T i).card ≤ V.card + I.card^2*B := by
  exact (overlap_sum _ _ _ sep).trans (Nat.add_le_add_right
    (card_le_card (biUnion_subset.mpr sub)) _)

@[simp] theorem card_block (w i : ℕ) : (block w i).card = w := by
  simp [block, Nat.card_Ico, Nat.add_mul]

theorem block_in {w i L : ℕ} (h : (i+1)*w ≤ L) : block w i ⊆ range L := by
  intro j hj
  exact mem_range.mpr (lt_of_lt_of_le (mem_Ico.mp hj).2 h)

theorem member_block {w i j : ℕ} (hw : 0 < w) :
    j ∈ block w i ↔ j/w = i := by
  change j ∈ Ico _ _ ↔ _
  rw [mem_Ico, ← Nat.le_div_iff_mul_le hw, ← Nat.div_lt_iff_lt_mul hw]
  omega

theorem palette_mono (H : EarlierSections) {A A' B B' : Finset ℕ}
    (ha : A ⊆ A') (hb : B ⊆ B') :
    palette H.R H.z A B ⊆ palette H.R H.z A' B' :=
  image_subset_image (product_subset_product ha hb)

end
end Erdos132
