import Erdos132.Centres

namespace Erdos132
open Finset
noncomputable section
open Classical

/-- §7, common centre on blocks. The factor eight is a convenient lower
bound on the proportion of original blocks retained. G is the reciprocal of g. -/
theorem common_centre (O : Outside) (V : ℕ → Finset ℂ) (b k s J Q F C : ℕ)
    (hQ : Q=(k*J)^2) (hq : 0<Q) (hJ : 0<J) (large : 4096*Q^19*J<s)
    (two : 4*Q^2*J < s) (budget : 100000*F^4 < b) (budget₂ : 200*F^2 ≤ b)
    (pdzRoom : C*k^3*(4*Q^2*J)^4<s)
    (pdz : ∀ (X Y : Finset ℂ) (a d : ℂ) (r t : ℝ), a≠d → 0<r → 0<t →
      Disjoint X Y → X.card=Y.card → (∀ x ∈ X, dist x a=r) →
      (∀ y ∈ Y, dist y d=t) → X.card^4 ≤ C*(lengths X Y).card^3)
    (few : 10000*(blockPairs (range b) (fun i j => ¬admissible V k s i j)).card < b^2)
    (dis : ∀ i < b, ∀ j < b, i≠j → Disjoint (V i) (V j))
    (line : ∀ a d : ℂ, a ≠ d →
      (((range b).biUnion V).filter (fun x => dist x a=dist x d)).card ≤ 2)
    (locus : ∀ f : Quad, (∃ z, f.atPoint z≠0) →
      200*F*((range b).filter (fun i => ∃ x ∈ V i, f.atPoint x=0)).card ≤ b)
    (once : ∀ v : ℂ, v ≠ 0 → ((range b).filter (fun i =>
      ∃ x ∈ V i, ∃ y ∈ V i, x-y=v)).card ≤ 1)
    (anchor : Anchors V b k s J F) :
    ∃ o : ℂ, ∃ U : Finset ℕ, U ⊆ range b ∧ b ≤ 8*U.card ∧
      ∀ i ∈ U, ∃ A : Finset ℂ, A ⊆ V i ∧ s ≤ (4*Q^2*J)*A.card ∧ ∃ r : ℝ,
        0<r ∧ ∀ x ∈ A, dist x o=r := by
  obtain ⟨I,sI,cI,M,hM,p,S,ch⟩ := select_motions V b k s J F (by omega) budget₂ few locus once anchor
  obtain ⟨T,sT,cT,assigned⟩ := assign_circles O V b k s J Q F hQ hq hJ large two budget
    few dis line I sI cI M hM p S ch
  choose! A sub size o R pos onC using assigned
  let bad := fun i j => ¬admissible V k s i j
  have sB : blockPairs T bad ⊆ blockPairs (range b) bad := by
    intro x hx
    obtain ⟨hp,hq⟩ := mem_blockPairs.mp hx
    exact mem_blockPairs.mpr ⟨product_subset_product sT sT hp,hq⟩
  obtain ⟨a,ha,ca⟩ := thin_row (card_pos.mp (by omega : 0<T.card)) bad
  have ca' := ca.trans (card_le_card sB)
  let B := T.filter (bad a)
  have bound : T.card*B.card ≤ (blockPairs (range b) bad).card := by
    convert ca' using 1
    congr 2
    ext i
    simp [B]
  let U := T \ B
  have cu : b ≤ 8*U.card := by
    apply Nat.le_of_not_gt
    intro h
    have ht := card_le_card_sdiff_add_card (s:=T) (t:=B)
    change T.card ≤ U.card+B.card at ht
    have hB : b ≤ 8*B.card := by omega
    change 10000*(blockPairs (range b) bad).card < _ at few
    nlinarith only [Nat.mul_le_mul cT hB,bound,few,Nat.zero_le (blockPairs (range b) bad).card]
  refine ⟨o a,U,sdiff_subset.trans sT,cu,?_⟩
  intro i hi
  obtain ⟨hi,hb⟩ := mem_sdiff.mp hi
  have hg : admissible V k s a i := by
    apply Classical.byContradiction
    intro h
    exact hb (mem_filter.mpr ⟨hi,h⟩)
  have same := centre_agreement pdzRoom pdz (size a ha) (size i hi)
    (sub a ha) (sub i hi) (dis a (mem_range.mp (sT ha)) i (mem_range.mp (sT hi)) hg.1)
    (pos a ha) (pos i hi) (onC a ha) (onC i hi) hg
  exact ⟨A i,sub i hi,size i hi,R i,pos i hi,by rw [same]; exact onC i hi⟩

end
end Erdos132
