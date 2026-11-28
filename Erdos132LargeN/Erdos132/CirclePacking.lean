import Erdos132.Cosets
import Erdos132.ChordCounts

namespace Erdos132
open Finset
open scoped Pointwise ComplexConjugate
noncomputable section
open Classical

/-- A maximal collection whose equal-radius pinned lists are disjoint.
Every nonzero point lies in a coset or conjugate coset of a representative. -/
theorem observers (X Q : Finset ℂ) {U : Finset Circle} (unit : ∀ x ∈ Q, ‖x‖=1)
    (hull : ∀ x ∈ Q, inHull U (phase x)) :
    ∃ C : Finset ℂ, C ⊆ X.erase 0 ∧ (C:Set ℂ).Pairwise (compatible Q) ∧
      ∀ x ∈ X, x≠0 → ∃ h ∈ C, inCoset U h x ∨ inCoset U (conj h) x := by
  let H := (X.erase 0).powerset.filter fun (c : Finset ℂ) => (c:Set ℂ).Pairwise (compatible Q)
  have ne : H.Nonempty := ⟨∅,by simp [H]⟩
  obtain ⟨C,hC,maximal⟩ := exists_max_image H card ne
  obtain ⟨sub,ok⟩ := mem_filter.mp hC
  have sub := mem_powerset.mp sub
  refine ⟨C,sub,ok,?_⟩
  intro x hx nz
  by_cases xc : x∈C
  · exact ⟨x,xc,Or.inl ⟨1,⟨1,by decide,by simp only [one_pow]; exact Subgroup.one_mem _⟩,by simp⟩⟩
  have miss : ∃ y ∈ C, ¬compatible Q x y := by
    apply Classical.byContradiction
    intro hn
    push_neg at hn
    have symm : Symmetric (compatible Q) := by
      rintro a b (h|h)
      · exact Or.inl h.symm
      · exact Or.inr h.symm
    have hI : insert x C ∈ H := mem_filter.mpr ⟨mem_powerset.mpr (insert_subset
      (mem_erase.mpr ⟨nz,hx⟩) sub),by rw [coe_insert]; exact ok.insert_of_symmetric symm (fun y hy _ => hn y hy)⟩
    have hh := maximal _ hI
    rw [card_insert_of_not_mem xc] at hh
    omega
  obtain ⟨y,hy,hn⟩ := miss
  simp only [compatible,not_or,not_not] at hn
  obtain ⟨t,hx',hy'⟩ := not_disjoint_iff.mp hn.2
  exact ⟨y,hy,equal_pins unit hull hn.1 hx' hy'⟩

private theorem packing_count (O : Outside) {X Q C : Finset ℂ} (sQ : Q ⊆ X) (fail : FailureCounts X)
    {U : Finset Circle} {r k : ℕ} (rank : U.card≤r) (unit : ∀ x ∈ Q, ‖x‖=1)
    (hull : ∀ x ∈ Q, inHull U (phase x)) (sC : C⊆X.erase 0) (ok : (C:Set ℂ).Pairwise (compatible Q))
    (hk : 0<k) (dense : X.card < k*Q.card) (big : 2*(8*k)^2*overlapBound O r < Q.card) :
    C.card<8*k := by
  apply Nat.lt_of_not_ge
  intro lots
  obtain ⟨J,sJ,cj⟩ := exists_subset_card_eq lots
  have nz (x) (hx : x∈J) := (mem_erase.mp (sC (sJ hx))).1
  have upper := overlap_in J (pinned Q) (sqLengths X X) (overlapBound O r) (by
    intro i hi t ht
    obtain ⟨q,hq,rfl⟩ := mem_image.mp ht
    exact sq_mem (mem_erase.mp (sC (sJ hi))).2 (sQ hq))
    (fun i hi j hj hn => pinned_overlap O rank unit hull (nz i hi) (nz j hj) (ok (sJ hi) (sJ hj) hn))
  have low := sum_floor J (fun i => 2*(pinned Q i).card) Q.card (fun i hi => by
    simpa [mul_comm] using circle_pins Q 1 unit i (nz i hi))
  rw [←mul_sum,cj] at low
  rw [cj] at upper
  nlinarith only [low,upper,fail.count,dense,big,Nat.mul_le_mul_right Q.card hk]

private theorem neighbour_count (O : Outside) {X Q C : Finset ℂ} {U : Finset Circle} {r : ℕ}
    (rank : U.card≤r) (unit : ∀ x ∈ Q, ‖x‖=1) (hull : ∀ x ∈ Q, inHull U (phase x))
    (sC : C ⊆ X.erase 0) (cover : ∀ x ∈ X, x≠0 → ∃ h ∈ C, inCoset U h x ∨ inCoset U (conj h) x)
    (p : ℂ) (hp : p≠0) (offC : ‖p‖≠1) :
    (X.filter (fun y => sqDist p y ∈ sqLengths Q Q)).card ≤ 1+C.card*(4*overlapBound O r) := by
  let N := X.filter fun y => sqDist p y ∈ sqLengths Q Q
  let S := fun h => N.filter (inCoset U h)
  let both := fun h : ℂ => S h ∪ S (conj h)
  have sub : N ⊆ insert 0 (C.biUnion both) := by
    intro x hx
    by_cases nz : x=0
    · simp [nz]
    obtain ⟨h,hh,hx'|hx'⟩ := cover x (mem_filter.mp hx).1 nz
    · exact mem_insert_of_mem (mem_biUnion.mpr ⟨h,hh,mem_union_left _ (mem_filter.mpr ⟨hx,hx'⟩)⟩)
    · exact mem_insert_of_mem (mem_biUnion.mpr ⟨h,hh,mem_union_right _ (mem_filter.mpr ⟨hx,hx'⟩)⟩)
  have cap (h : ℂ) (hn : h≠0) : (S h).card ≤ 2*overlapBound O r :=
    coset_neighbours O rank _ Q unit hull p h hp offC hn (fun x hx =>
      ⟨(mem_filter.mp hx).2,(mem_filter.mp (mem_filter.mp hx).1).2⟩)
  have c := sum_cap C (fun h => (both h).card) (4*overlapBound O r) (by
    intro h hh
    have n := (mem_erase.mp (sC hh)).1
    have l := cap h n
    have r := cap (conj h) (by simpa using n)
    have := card_union_le (S h) (S (conj h))
    dsimp only [both]; omega)
  have s := (card_le_card sub).trans (card_insert_le ..)
  have b := card_biUnion_le (s:=C) (t:=both)
  change (∑ i ∈ C, (both i).card) ≤ _ at c
  change N.card ≤ _
  omega

def circleCutoff (O : Outside) (k : ℕ) :=
  let B := overlapBound O (2*(2*k)^2)
  1+k*(2*(8*k)^2*B+2*(1+8*k*(4*B)+3))

theorem normalized_occupancy (O : Outside) (k : ℕ) (hk : 0<k) (X : Finset ℂ)
    (fail : FailureCounts X) (big : circleCutoff O k ≤ X.card) (base : (1:ℂ) ∈ unitRim X) :
    k*(unitRim X).card ≤ X.card := by
  apply Nat.le_of_not_gt
  intro dense
  let Q := unitRim X
  let r := 2*(2*k)^2
  let B := overlapBound O r
  let j := 8*k
  change X.card<k*Q.card at dense
  have room : 2*j^2*B+2*(1+j*(4*B)+3)<Q.card := by
    apply Nat.lt_of_mul_lt_mul_left (a:=k)
    change 1+k*(2*j^2*B+2*(1+j*(4*B)+3)) ≤ X.card at big
    omega
  obtain ⟨U,rank,hull⟩ := rim_rank X fail k dense.le base
  have unit (x) (hx : x∈Q) := (mem_filter.mp hx).2
  obtain ⟨C,sC,ok,cover⟩ := observers X Q unit hull
  have small := packing_count O (show Q ⊆ X from filter_subset ..) fail rank unit hull sC ok hk dense
    (show 2*j^2*B<Q.card by omega)
  change C.card<j at small
  have cap := ambient_chords fail (H:=1+j*(4*B)) (by
    intro p hp hn offC
    exact (neighbour_count O rank unit hull sC cover p hn offC).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ small.le) 1)) base
  change Q.card ≤ _ at cap
  omega

end
end Erdos132
