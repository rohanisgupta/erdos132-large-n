import Section8.Budget
import Section8.Scale

namespace Erdos132
open Finset
noncomputable section
open Classical

def reaches (H : EarlierSections) (w : ℕ) (A T : Finset ℕ) :=
  A.filter fun i => ∃ j ∈ T, Good H w i j

theorem between_large {H b w} (hb : 1000*(badPairs H b w).card < b^2)
    {A T : Finset ℕ} (ha : A ⊆ range b) (ht : T ⊆ range b)
    (ca : b ≤ 10*A.card) (ct : b ≤ 10*T.card) :
    ∃ i ∈ A, ∃ j ∈ T, Good H w i j := by
  classical
  by_contra! hn
  have sub : A ×ˢ T ⊆ badPairs H b w := by
    intro p hp
    obtain ⟨hi,hj⟩ := mem_product.mp hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨ha hi,ht hj⟩,hn _ hi _ hj⟩
  have h := card_le_card sub
  rw [card_product] at h
  nlinarith only [Nat.mul_le_mul ca ct,h,hb,Nat.zero_le (badPairs H b w).card]

theorem many_reaching {H b w} (hb : 1000*(badPairs H b w).card < b^2)
    {A T : Finset ℕ} (ha : A ⊆ range b) (ht : T ⊆ range b)
    (ca : b ≤ 2*A.card) (ct : b ≤ 3*T.card) : b ≤ 3*(reaches H w A T).card := by
  classical
  by_contra! hf
  let missed := A.filter fun i => ¬ ∃ j ∈ T, Good H w i j
  have hsum := filter_card_add_filter_neg_card_eq_card (s:=A) (fun i => ∃ j ∈ T, Good H w i j)
  change (reaches H w A T).card + missed.card = A.card at hsum
  obtain ⟨i,hi,j,hj,hgood⟩ := between_large hb
    (show missed ⊆ range b from (filter_subset ..).trans ha) ht (by omega) (by omega)
  exact (mem_filter.mp hi).2 ⟨j,hj,hgood⟩

end
end Erdos132
