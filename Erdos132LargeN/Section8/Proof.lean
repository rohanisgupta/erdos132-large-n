import Section8.FinalCount

namespace Erdos132
open Finset
noncomputable section
open Classical

/-- Assemble the scale, the good partners, and the final distance count. -/
theorem proveSection8 (H : EarlierSections) : False := by
  classical
  obtain ⟨b,w,hw,large,nBlocks,hlen,htrim,hP,hL⟩ := chosenScale H
  have bad := paddedEstimate H hw hlen htrim nBlocks
  let P := richSet H (2*H.E) b w
  let L := lights H b w
  let P' := reaches H w P P
  let L' := reaches H w L P'
  have psub : P ⊆ range b := filter_subset ..
  have lsub : L ⊆ range b := filter_subset ..
  have p'sub : P' ⊆ P := filter_subset ..
  have l'sub : L' ⊆ L := filter_subset ..
  change b ≤ 2*P.card at hP
  change b ≤ 2*L.card at hL
  have p'card : b ≤ 3*P'.card := many_reaching bad psub psub hP (by omega)
  have l'card : b ≤ 3*L'.card := many_reaching bad lsub (p'sub.trans psub) hL p'card
  have endPt (i) (hi : i ∈ range b) : (i+1)*w ≤ H.L :=
    (Nat.mul_le_mul_right w (mem_range.mp hi)).trans hlen
  have toRankSize (t : ℕ) (h : w ≤ (2*H.E)*t) : w ≤ H.D*t :=
    h.trans (Nat.mul_le_mul_right _ H.constants.2.2.2.1)
  have few (i) (hi : i ∈ L') : (colours H w i).card < H.M := by
    obtain ⟨j,hj,hij⟩ := (mem_filter.mp hi).2
    obtain ⟨k,hk,hjk⟩ := (mem_filter.mp hj).2
    obtain ⟨a,ha⟩ := (mem_filter.mp (p'sub hj)).2
    obtain ⟨c,hc⟩ := (mem_filter.mp hk).2
    have ej := endPt _ (psub (p'sub hj))
    have ek := endPt _ (psub hk)
    have rank := rank_in_blocks ej ek hw (toRankSize _ ha) (toRankSize _ hc) hjk
    exact few_colours (endPt _ (lsub (l'sub hi))) ej large ha rank hij
  obtain ⟨i,hi,j,hj,hgood⟩ := between_large bad (l'sub.trans lsub) (l'sub.trans lsub)
    (by omega) (by omega)
  exact finalCount large (endPt _ (lsub (l'sub hi))) (endPt _ (lsub (l'sub hj)))
    (mem_filter.mp (l'sub hi)).2 (mem_filter.mp (l'sub hj)).2 (few i hi) (few j hj) hgood

end
end Erdos132
