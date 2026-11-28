import Section8.Counting

namespace Erdos132
open Finset
noncomputable section
open Classical

def Good (H : EarlierSections) (w i j : ℕ) : Prop :=
  i ≠ j ∧ (palette H.R H.z (block w i) (block w j)).card ≤ H.K*w
def badPairs (H : EarlierSections) (b w : ℕ) : Finset (ℕ × ℕ) :=
  (range b ×ˢ range b).filter fun p => ¬ Good H w p.1 p.2
def interior (b i : ℕ) := 0 < i ∧ i+1 < b
def apart (i j : ℕ) := i+3 ≤ j ∨ j+3 ≤ i

/-- Ordered version, including the diagonal. The ninefold overlap comes from
three possible padded intervals for each coordinate of a step. -/
theorem paddedEstimate (H : EarlierSections) {b w : ℕ} (hw : 0 < w)
    (hN : b*w ≤ H.L) (hL : H.L ≤ 2*(b*w)) (hb : 10^6 ≤ b) :
    1000*(badPairs H b w).card < b^2 := by
  classical
  let bad := badPairs H b w
  let C := bad.filter fun p => interior b p.1 ∧ interior b p.2 ∧ apart p.1 p.2
  let F := fun (i : ℕ × ℕ) => pad H.L w i.1 ×ˢ pad H.L w i.2
  let V := range H.L ×ˢ range H.L
  have mult (p : ℕ × ℕ) : (C.filter (p ∈ F ·)).card ≤ 9 := by
    let T := fun j : ℕ => Icc (j/w-1) (j/w+1)
    have bound (j : ℕ) : (T j).card ≤ 3 := by simp [T, Nat.card_Icc]; omega
    have sub : C.filter (p ∈ F ·) ⊆ T p.1 ×ˢ T p.2 := by
      intro i hi
      have h := mem_product.mp (mem_filter.mp hi).2
      have h1 := (mem_filter.mp h.1).2
      have h2 := (mem_filter.mp h.2).2
      apply mem_product.mpr
      constructor <;> apply mem_Icc.mpr <;> dsimp at * <;> omega
    calc
      _ ≤ _ := card_le_card sub
      _ = _ := card_product _ _
      _ ≤ _ := Nat.mul_le_mul (bound _) (bound _)
  have charge := weighted_cover C V F H.weight 9
    (fun _ _ => product_subset_product (filter_subset ..) (filter_subset ..))
    (fun p _ => by convert mult p using 2; ext; simp)
  have small := sum_floor C (fun i => ∑ p ∈ F i, H.weight p) (H.K*w*w) (by
    intro p hp
    obtain ⟨hpbad, hi, hj, hf⟩ := mem_filter.mp hp
    have hnot := (mem_filter.mp hpbad).2
    have hdiff : p.1 ≠ p.2 := by rcases hf with h|h <;> omega
    have hmany : H.K*w < (palette H.R H.z (block w p.1) (block w p.2)).card := by
      exact lt_of_not_ge (fun h => hnot ⟨hdiff,h⟩)
    have hcorner := H.corner w p.1 p.2 hw hi.1 hj.1
      ((Nat.mul_le_mul_right w hi.2).trans hN)
      ((Nat.mul_le_mul_right w hj.2).trans hN) hf
    have h1 := Nat.mul_le_mul_left w (show H.K*w ≤
      (palette H.R H.z (block w p.1) (block w p.2)).card-1 by omega)
    rw [Nat.mul_comm w (H.K*w)] at h1
    exact h1.trans hcorner)
  have hcharge : C.card*(H.K*w*w) ≤ 72*b*w*H.m := calc
    _ ≤ _ := small.trans charge
    _ ≤ 9*(4*H.L*H.m) := Nat.mul_le_mul_left _ H.variation
    _ ≤ _ := by nlinarith [Nat.mul_le_mul_right H.m hL]
  have hm : H.m ≤ H.density*(b*w) := by
    have := H.rankCount.trans H.chain.1
    have := Nat.mul_le_mul_left H.density hL
    nlinarith
  have hm' : 10^6*H.m ≤ H.K*(b*w) := calc
    _ ≤ _ := Nat.mul_le_mul_left _ hm
    _ = (10^6*H.density)*(b*w) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ H.constants.1
  have hC : 10^6*C.card ≤ 72*b^2 := by
    have hk := H.positive.2.2.2.1
    apply Nat.le_of_mul_le_mul_right (c := H.K*w*w) _ (by positivity)
    calc
      _ = 10^6*(C.card*(H.K*w*w)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hcharge
      _ = (72*b*w)*(10^6*H.m) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hm'
      _ = _ := by ring
  let E : Finset ℕ := {0,b-1}
  let near := (range b ×ˢ range b).filter fun p => ¬ apart p.1 p.2
  have nearBound : near.card ≤ b*5 := by
    have h := card_eq_sum_card_fiberwise (s := near) (t := range b) (f := Prod.fst)
      (fun p hp => (mem_product.mp (mem_filter.mp hp).1).1)
    rw [h]
    apply (sum_cap _ _ _ ?_).trans_eq (by rw [card_range])
    intro i hi
    have sub : near.filter (fun p => p.1 = i) ⊆ {i} ×ˢ Icc (i-2) (i+2) := by
      intro p hp
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      have hn := (mem_filter.mp hp).2
      simp only [apart] at hn
      exact mem_product.mpr ⟨mem_singleton.mpr he, mem_Icc.mpr (by omega)⟩
    have := card_le_card sub
    simp [Nat.card_Icc] at this
    omega
  have sub : bad ⊆ ((C ∪ (E ×ˢ range b)) ∪ (range b ×ˢ E)) ∪ near := by
    intro p hp
    obtain ⟨hr,_⟩ := mem_filter.mp hp
    obtain ⟨hi,hj⟩ := mem_product.mp hr
    by_cases h : apart p.1 p.2
    · by_cases h1 : interior b p.1
      · by_cases h2 : interior b p.2
        · exact mem_union_left _ (mem_union_left _ (mem_union_left _
            (mem_filter.mpr ⟨hp,h1,h2,h⟩)))
        · have he : p.2 ∈ E := by simp [E]; simp [interior] at h2; simp at hj; omega
          exact mem_union_left _ (mem_union_right _ (mem_product.mpr ⟨hi,he⟩))
      · have he : p.1 ∈ E := by simp [E]; simp [interior] at h1; simp at hi; omega
        exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_product.mpr ⟨he,hj⟩)))
    · exact mem_union_right _ (mem_filter.mpr ⟨hr,h⟩)
  have hbad := card_le_card sub
  have h1 := card_union_le C (E ×ˢ range b)
  have h2 := card_union_le (C ∪ (E ×ˢ range b)) (range b ×ˢ E)
  have h3 := card_union_le ((C ∪ (E ×ˢ range b)) ∪ (range b ×ˢ E)) near
  simp only [card_product,card_range] at h1 h2
  have he : E.card ≤ 2 := card_le_two
  have hfinal : bad.card ≤ C.card+9*b := by
    nlinarith [Nat.mul_le_mul_right b he]
  change 1000*bad.card < b^2
  nlinarith [Nat.mul_le_mul_right b hb]

end
end Erdos132
