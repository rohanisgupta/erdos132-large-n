import Erdos132.Corners
import Erdos132.BlockGeometry

namespace Erdos132
open Finset
noncomputable section
open Classical

/-- The early count uses one width-s sample in each full width-2s block.
Its neighbouring width-s intervals provide the margins. Any step can be
charged at most nine times, even when padding intervals overlap. -/
theorem early_budget {X} (H : AcuteChain X) (s b k : ℕ) (hs : 0<s) (hb : 100000<b)
    (hk : 10^12≤k) (full : b*(2*s)≤H.ell) (density : X.card≤72*(b*s))
    (rank : 2*(distances X).card≤X.card) :
    10000*(blockPairs (range b) (fun i j => ¬admissible (central H.P s) k s i j)).card<b^2 := by
  let R := H.tableOf
  let V := central H.P s
  let B := blockPairs (range b) fun i j => ¬admissible V k s i j
  let far := fun i j : ℕ => i+2≤j ∨ j+2 ≤ i
  let C := B.filter fun p => 0<p.1 ∧ 0<p.2 ∧ far p.1 p.2
  let F := fun (p : ℕ × ℕ) => pad H.ell s (2*p.1) ×ˢ pad H.ell s (2*p.2)
  have count := weighted_cover C (range H.ell ×ˢ range H.ell) F R.weight 9
    (fun _ _ => product_subset_product (filter_subset ..) (filter_subset ..)) (by
      intro p _
      let I := fun j : ℕ => Icc (j/s/2-1) (j/s/2+1)
      have cap (j) : (I j).card≤3 := by simp [I,Nat.card_Icc]; omega
      have sub : C.filter (p∈F ·) ⊆ I p.1 ×ˢ I p.2 := by
        intro v hv
        obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp hv).2
        obtain ⟨_,a,a'⟩ := mem_filter.mp a
        obtain ⟨_,b,b'⟩ := mem_filter.mp b
        exact mem_product.mpr ⟨mem_Icc.mpr (by omega),mem_Icc.mpr (by omega)⟩
      have c := (card_le_card sub).trans ((card_product ..).le.trans (Nat.mul_le_mul (cap _) (cap _)))
      convert c using 2; ext; simp)
  have each (p : ℕ × ℕ) (hp : p∈C) : k*s*s ≤ ∑ q ∈ F p, R.weight q := by
    obtain ⟨bad,lo,lo',hf⟩ := mem_filter.mp hp
    obtain ⟨mem,ng⟩ := mem_blockPairs.mp bad
    obtain ⟨ii,jj⟩ := mem_product.mp mem
    have ic := mem_range.mp ii
    have jc := mem_range.mp jj
    have diff : p.1≠p.2 := by rcases hf with h|h <;> omega
    have many : k*s < (lengths (V p.1) (V p.2)).card := lt_of_not_ge (fun le => ng ⟨diff,le⟩)
    have room {i : ℕ} (hi : i<b) : (2*i+2)*s≤H.ell := by
      have := Nat.mul_le_mul_right s (show 2*i+2≤2*b by omega); nlinarith only [this,full]
    have localCard := rank_labels H (central_inside ic full) (central_inside jc full)
    change (R.labels (block s (2*p.1)) (block s (2*p.2))).card=(lengths (V p.1) (V p.2)).card at localCard
    have co := R.corner hs (show 0<2*p.1 by omega) (show 0<2*p.2 by omega)
      (room ic) (room jc) (by rcases hf with h|h <;> omega)
    rw [localCard] at co
    exact (by rw [Nat.mul_comm (k*s) s]; exact Nat.mul_le_mul_left s (by omega) : k*s*s ≤
      s*((lengths (V p.1) (V p.2)).card-1)).trans co
  have lo := sum_floor C _ _ each
  have cap : C.card*(k*s*s) ≤ 36*(72*(b*s))^2 := by
    have l := (H.length_le).trans density
    have m : (distances X).card ≤ 72*(b*s) := by omega
    have bound := Nat.mul_le_mul l m
    have total := R.variation
    change _ ≤ 4*H.ell*(distances X).card at total
    nlinarith only [lo,count,total,bound]
  have cC : 20000*C.card ≤ b^2 := by
    apply Nat.le_of_mul_le_mul_right (c:=k*s*s) _ (by positivity)
    have bound := Nat.mul_le_mul_right (b^2*s^2) hk
    nlinarith only [Nat.mul_le_mul_left 20000 cap,bound,Nat.zero_le (b^2*s^2)]
  let near := blockPairs (range b) (fun i j => ¬far i j)
  have cN : near.card≤3*b := by
    rw [show near=blockPairs (range b) _ from rfl,rows_count]
    conv_rhs => rw [mul_comm 3 b,←card_range b]
    apply sum_cap
    intro i _
    have bound : (Icc (i-1) (i+1)).card ≤ 3 := by rw [Nat.card_Icc]; omega
    apply le_trans _ bound
    apply card_le_card
    intro j hj
    simp only [mem_filter,far,not_or] at hj
    exact mem_Icc.mpr (by omega)
  let E := ({0}:Finset ℕ) ×ˢ range b ∪ range b ×ˢ ({0}:Finset ℕ)
  have cE : E.card≤2*b := by
    have h := card_union_le (({0}:Finset ℕ) ×ˢ range b) (range b ×ˢ ({0}:Finset ℕ))
    simpa [E,two_mul] using h
  have incl : B ⊆ C ∪ near ∪ E := by
    intro p hp
    obtain ⟨mem,ng⟩ := mem_blockPairs.mp hp
    obtain ⟨hi,hj⟩ := mem_product.mp mem
    by_cases hf : far p.1 p.2
    · by_cases h1 : p.1=0
      · exact mem_union_right _ (mem_union_left _ (mem_product.mpr ⟨mem_singleton.mpr h1,hj⟩))
      by_cases h2 : p.2=0
      · exact mem_union_right _ (mem_union_right _ (mem_product.mpr ⟨hi,mem_singleton.mpr h2⟩))
      exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp,by omega,by omega,hf⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_blockPairs.mpr ⟨mem,hf⟩))
  have s0 := (card_le_card incl).trans (card_union_le ..)
  have s1 := card_union_le C near
  change 10000*B.card < b^2
  nlinarith only [s0,s1,cC,cN,cE,Nat.mul_lt_mul_of_pos_right hb (show 0<b by omega)]

end
end Erdos132
