import Erdos132.ChainGeometry

namespace Erdos132
open Finset
noncomputable section
open Classical

def distanceRank (X : Finset ℂ) (d : ℝ) := ((distances X).filter (·≤d)).card
theorem rank_mono (X : Finset ℂ) : Monotone (distanceRank X) :=
  fun _ _ h => card_le_card ((fun _ hy => mem_filter.mpr ⟨(mem_filter.mp hy).1,(mem_filter.mp hy).2.trans h⟩))
theorem rank_inj (X : Finset ℂ) : Set.InjOn (distanceRank X) (lengths X X) := by
  have strict {a b : ℝ} (ha : a∈lengths X X) (hb : b∈lengths X X) (lt : a<b) :
      distanceRank X a<distanceRank X b := by
    obtain ⟨⟨p,q⟩,_,he⟩ := mem_image.mp ha
    have pos : 0<b := (dist_nonneg.trans_eq he).trans_lt lt
    apply card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨fun _ ht => mem_filter.mpr ⟨(mem_filter.mp ht).1,(mem_filter.mp ht).2.trans lt.le⟩,?_⟩
    intro eq
    have yes : b∈(distances X).filter (·≤b) := mem_filter.mpr ⟨mem_erase.mpr ⟨pos.ne',hb⟩,le_rfl⟩
    rw [←eq] at yes
    exact (not_le_of_gt lt) (mem_filter.mp yes).2
  intro a ha b hb he
  rcases lt_trichotomy a b with lt|eq|gt
  · exact ((strict ha hb lt).ne he).elim
  · exact eq
  · exact ((strict hb ha gt).ne he.symm).elim

structure RankTable (L m : ℕ) where
  atCell : ℕ → ℕ → ℕ
  bound : ∀ i j, atCell i j≤m
  symm : ∀ i j, atCell i j=atCell j i
  right : ∀ i j k, i≤j → j≤k → k<L → atCell i j≤atCell i k
  left : ∀ i j k, i≤j → j≤k → k<L → atCell k j≤atCell k i

def AcuteChain.tableOf {X} (H : AcuteChain X) : RankTable H.ell (distances X).card where
  atCell i j := distanceRank X (dist (H.P i) (H.P j))
  bound _ _ := card_filter_le .. 
  symm i j := congrArg _ (dist_comm ..)
  right i j k ij jk lim := by
    rcases lt_or_eq_of_le jk with lt|rfl
    · exact rank_mono X (H.far_right ij lt lim).le
    · rfl
  left i j k ij jk lim := by
    rcases lt_or_eq_of_le ij with lt|rfl
    · exact rank_mono X (H.far_left lt jk lim).le
    · rfl

namespace RankTable
variable {L m : ℕ} (H : RankTable L m)

def labels (I J : Finset ℕ) := (I ×ˢ J).image (fun p => H.atCell p.1 p.2)
def rowLevel (i j : ℕ) :=
  if min j (L-1) ≤ i then m-H.atCell i (min j (L-1)) else m+H.atCell i (min j (L-1))
def step (i j : ℕ) := H.rowLevel i (j+1)-H.rowLevel i j
def weight (p : ℕ × ℕ) := H.step p.1 p.2+H.step p.2 p.1

private theorem level_mono {i} (hi : i<L) : Monotone (H.rowLevel i) := by
  intro j k le
  have h := min_le_min_right (L-1) le
  have lim : min k (L-1)<L := by omega
  unfold rowLevel
  split_ifs with hj hk hk
  · exact Nat.sub_le_sub_left (H.left _ _ _ h hk hi) m
  · omega
  · omega
  · exact Nat.add_le_add_left (H.right _ _ _ (by omega) h lim) m

theorem variation : ∑ p ∈ range L ×ˢ range L, H.weight p ≤ 4*L*m := by
  have row (i) (hi : i ∈ range L) : ∑ j ∈ range L, H.step i j ≤ 2*m := by
    unfold step
    rw [sum_range_tsub (H.level_mono (mem_range.mp hi))]
    have b := H.bound i (min L (L-1))
    unfold rowLevel; split_ifs <;> omega
  have total := sum_cap (range L) (fun i => ∑ j ∈ range L, H.step i j) (2*m) row
  rw [card_range] at total
  simp only [weight,sum_product,sum_add_distrib]
  rw [sum_comm (s:=range L) (t:=range L) (f:=fun i j => H.step j i)]
  nlinarith only [total]

/-- Telescoping in an interval of a single row dominates the absolute change
between any two of its entries. -/
theorem row_range {i a b l u : ℕ} (hi : i<L) (ha : l≤a) (hab : a≤b) (hb : b<u) (lim : u≤L) :
    H.atCell i b ≤ H.atCell i a + ∑ j ∈ Ico l u,H.step i j ∧
    H.atCell i a ≤ H.atCell i b + ∑ j ∈ Ico l u,H.step i j := by
  have mono := H.level_mono hi
  have telescope : H.rowLevel i b ≤ H.rowLevel i a + ∑ j ∈ Ico a b,H.step i j := by
    induction b,hab using Nat.le_induction with
    | base => simp
    | succ b h ih =>
      rw [sum_Ico_succ_top h]
      have prev := ih (by omega)
      have jump := mono (Nat.le_succ b)
      change H.rowLevel i (b+1) ≤ H.rowLevel i a + ((∑ j ∈ Ico a b, H.step i j) +
        (H.rowLevel i (b+1)-H.rowLevel i b))
      change H.rowLevel i b ≤ H.rowLevel i (b+1) at jump
      omega
  have inc : Ico a b ⊆ Ico l u := fun x hx => mem_Ico.mpr
    ⟨ha.trans (mem_Ico.mp hx).1,(mem_Ico.mp hx).2.trans hb⟩
  have sum := Finset.sum_le_sum_of_subset inc (f:=H.step i)
  have aa := H.bound i a
  have bb := H.bound i b
  simp only [rowLevel,min_eq_left (show a≤L-1 by omega),min_eq_left (show b≤L-1 by omega)] at telescope
  split_ifs at telescope with h1 h2 h2
  · have := H.left a b i hab h1 hi
    omega
  · omega
  · omega
  · have := H.right i a b (by omega) hab (by omega)
    omega

end RankTable

theorem rank_labels {X} (H : AcuteChain X) {I J : Finset ℕ} (si : I⊆range H.ell) (sj : J⊆range H.ell) :
    (H.tableOf.labels I J).card=(lengths (I.image H.P) (J.image H.P)).card := by
  have eq : H.tableOf.labels I J=(lengths (I.image H.P) (J.image H.P)).image (distanceRank X) := by
    ext t
    simp only [RankTable.labels,AcuteChain.tableOf,lengths,mem_image,mem_product,Prod.exists]
    constructor
    · rintro ⟨i,j,⟨hi,hj⟩,rfl⟩
      exact ⟨_,⟨_,_,⟨⟨i,hi,rfl⟩,⟨j,hj,rfl⟩⟩,rfl⟩,rfl⟩
    · rintro ⟨_,⟨_,_,⟨⟨i,hi,rfl⟩,⟨j,hj,rfl⟩⟩,rfl⟩,rfl⟩
      exact ⟨i,j,⟨hi,hj⟩,rfl⟩
  rw [eq]
  apply card_image_of_injOn (rank_inj X |>.mono _)
  apply labels_mono <;> intro x hx <;> obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  · exact H.mem _ (mem_range.mp (si hi))
  · exact H.mem _ (mem_range.mp (sj hi))

end
end Erdos132
