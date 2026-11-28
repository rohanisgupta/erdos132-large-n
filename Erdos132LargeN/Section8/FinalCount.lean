import Section8.Colours

namespace Erdos132
open Finset
noncomputable section
open Classical

/-- The two chosen nonrich blocks cannot be good partners. Split their ordered
radius pairs into the two orders, so no distinct unordered pair is counted twice
within either sum. This implements the factor two for duplicate tables. -/
theorem finalCount {H : EarlierSections} {w i j : ℕ} (hw : H.H₀ < w)
    (di : (i+1)*w ≤ H.L) (dj : (j+1)*w ≤ H.L)
    (darkI : ¬Rich H H.E w i) (darkJ : ¬Rich H H.E w j)
    (fewI : (colours H w i).card < H.M) (fewJ : (colours H w j).card < H.M)
    (good : Good H w i j) : False := by
  classical
  let I := kept H w i
  let J := kept H w j
  let A := groupAt H w i
  let C := groupAt H w j
  let P := I ×ˢ J
  let V := palette H.R H.z (block w i) (block w j)
  let T := fun (p : ℝ×ℝ) => palette H.R H.z (A p.1) (C p.2)
  have hwpos : 0<w := by omega
  have kpos := H.positive.2.2.2.1
  have hE := H.constants.2.1
  have hM := H.constants.2.2.2.2.1
  obtain ⟨massI,numI⟩ := retained_mass hwpos darkI fewI
  obtain ⟨_,numJ⟩ := retained_mass hwpos darkJ fewJ
  change 3*w ≤ 4*∑ a ∈ I, (A a).card at massI
  change 3*H.E ≤ 4*I.card at numI
  change 3*H.E ≤ 4*J.card at numJ
  obtain ⟨a₀,ha₀⟩ := card_pos.mp (show 0<I.card by omega)
  obtain ⟨c₀,hc₀⟩ := card_pos.mp (show 0<J.card by omega)
  have hAi (a) (ha : a ∈ I) : Rim H (A a) a := rim_of_colour di (mem_filter.mp ha).1
  have hCj (c) (hc : c ∈ J) : Rim H (C c) c := rim_of_colour dj (mem_filter.mp hc).1
  have sizeI (a) (ha : a ∈ I) : w ≤ H.D*(A a).card :=
    (mem_filter.mp ha).2.trans (Nat.mul_le_mul_right _ hM)
  have sizeJ (c) (hc : c ∈ J) : w ≤ H.D*(C c).card :=
    (mem_filter.mp hc).2.trans (Nat.mul_le_mul_right _ hM)
  have ri (a) (ha : a ∈ I) : Ranked H (A a) :=
    rank_in_blocks di dj hwpos (sizeI _ ha) (sizeJ _ hc₀) good
  have gr : Good H w j i := ⟨good.1.symm,by rw [palette_swap (H:=H)]; exact good.2⟩
  have rj (c) (hc : c ∈ J) : Ranked H (C c) :=
    rank_in_blocks dj di hwpos (sizeJ _ hc) (sizeI _ ha₀) gr
  have cardinal : P.card ≤ H.M*H.M := by
    rw [show P = I ×ˢ J from rfl,card_product]
    apply Nat.mul_le_mul
    · exact (card_le_card (filter_subset ..)).trans fewI.le
    · exact (card_le_card (filter_subset ..)).trans fewJ.le
  have bound (S : Finset (ℝ×ℝ)) (sub : S ⊆ P)
      (order : (∀ p ∈ S, p.1 ≤ p.2) ∨ (∀ p ∈ S, p.2 ≤ p.1)) :
      ∑ p ∈ S, (T p).card ≤ H.K*w + H.M^4*H.B := by
    have hsq : S.card^2 ≤ H.M^4 := by
      have h := (card_le_card sub).trans cardinal
      nlinarith only [Nat.mul_le_mul h h]
    apply (overlap_in S T V H.B (fun _ _ => palette_mono H (filter_subset ..) (filter_subset ..)) ?_).trans
      (Nat.add_le_add good.2 (Nat.mul_le_mul_right H.B hsq))
    intro p hp q hq neq
    obtain ⟨hp1,hp2⟩ := mem_product.mp (sub hp)
    obtain ⟨hq1,hq2⟩ := mem_product.mp (sub hq)
    apply compareTables (hAi _ hp1) (hCj _ hp2) (hAi _ hq1) (hCj _ hq2)
      (ri _ hp1) (rj _ hp2) (ri _ hq1) (rj _ hq2)
    intro he
    rcases parameter_rigidity (hAi _ hp1).pos (hCj _ hp2).pos
        (hAi _ hq1).pos (hCj _ hq2).pos he with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact neq (Prod.ext h1 h2)
    · rcases order with ord | ord <;>
        have hpq := ord p hp <;> have hqp := ord q hq <;>
        apply neq <;> apply Prod.ext <;> linarith only [hpq,hqp,h1,h2]
  let asc := fun p : ℝ × ℝ => p.1 ≤ p.2
  have up := bound (P.filter asc) (filter_subset ..)
    (Or.inl (fun p hp => (mem_filter.mp hp).2))
  have down := bound (P.filter (fun p => ¬asc p)) (filter_subset ..)
    (Or.inr (fun p hp => le_of_not_ge (mem_filter.mp hp).2))
  have split := sum_filter_add_sum_filter_not P asc (fun p => (T p).card)
  simp only [sum_filter] at up down split
  have high : (∑ p ∈ P, (T p).card) ≤ 2*(H.K*w + H.M^4*H.B) := by omega
  have low : J.card*(∑ a ∈ I, (A a).card) ≤ 2*∑ p ∈ P, (T p).card := by
    calc
      _ = ∑ p ∈ P, (A p.1).card := by simp [P,sum_product,mul_sum]
      _ ≤ ∑ p ∈ P, 2*(T p).card := by
        apply sum_le_sum
        intro p hp
        obtain ⟨h1,h2⟩ := mem_product.mp hp
        simpa [T,mul_comm] using palette_left (hAi _ h1) (hCj _ h2)
      _ = _ := (mul_sum ..).symm
  have cnt := Nat.mul_le_mul numJ massI
  have err : H.M^4*H.B ≤ w := by have := error_room H hw; omega
  have kbound := Nat.mul_le_mul_right w kpos
  rw [hE] at cnt
  nlinarith only [cnt,high,low,err,kbound,hwpos]

end
end Erdos132
