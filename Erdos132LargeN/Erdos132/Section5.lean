import Erdos132.QuadraticLoci
import Erdos132.Section3

namespace Erdos132
open Finset
noncomputable section
open Classical

/-- Integer denominators for the cubed distance bounds of Pach–de Zeeuw. -/
def conicConstant (O : Outside) : ℕ := O.singleConic.choose
def circleConstant (O : Outside) : ℕ := O.twoCircles.choose

/-- Ambient size sufficient for reciprocal density k on every exceptional locus. -/
def locusCutoff (O : Outside) (k : ℕ) : ℕ :=
  max (circleCutoff O k) (conicConstant O*k^4+4*k+1)

/-- A nonzero quadratic contains at most n/k vertices of the acute chain.
A line component and a positive-radius circle are handled separately. -/
theorem exceptional_locus (O : Outside) {X : Finset ℂ} (H : AcuteChain X)
    (fail : FailureCounts X) (rank : 2*(distances X).card≤X.card)
    (k : ℕ) (hk : 0<k) (large : locusCutoff O k ≤ X.card) (f : Quad)
    (nonzero : ∃ z, f.atPoint z≠0) :
    k*((range H.ell).filter (fun i => f.atPoint (H.P i)=0)).card≤X.card := by
  let I := (range H.ell).filter fun i => f.atPoint (H.P i)=0
  let P := I.image H.P
  have subI : I ⊆ range H.ell := filter_subset _ _
  have count : P.card=I.card := card_image_of_injOn (H.injective.mono (show (I : Set ℕ) ⊆ ↑(range H.ell) from subI))
  have ambient : P ⊆ X := by
    intro x h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact H.mem i (mem_range.mp (subI hi))
  have zero : ∀ p ∈ P, f.atPoint p=0 := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact (mem_filter.mp hi).2
  have size := (le_max_right _ _).trans large
  change conicConstant O*k^4+4*k+1≤X.card at size
  change k*I.card ≤ _
  by_cases line : f.hasLine
  · have hl : I.card≤4 := line_locus H f nonzero line
    exact (Nat.mul_le_mul_left k hl).trans (by omega)
  rw [←count]
  by_cases circ : f.hasCircle
  · obtain ⟨o,R,pos,contain⟩ := circle_locus f nonzero circ
    have incl : P ⊆ X.filter (fun p => dist p o=R) := fun p hp =>
      mem_filter.mpr ⟨ambient hp,contain p (zero p hp)⟩
    exact (Nat.mul_le_mul_left k (card_le_card incl)).trans
      (circle_occupancy O k hk X fail ((le_max_left _ _).trans large) o R pos)
  by_cases small : P.card≤1
  · exact (Nat.mul_le_mul_left k small).trans (by omega)
  have incl : distances P ⊆ distances X := fun t ht =>
    mem_erase.mpr ⟨(mem_erase.mp ht).1,labels_mono ambient ambient (mem_erase.mp ht).2⟩
  have cp : P.card^4≤conicConstant O*(distances P).card^3 :=
    O.singleConic.choose_spec.2 f P (by omega) line circ zero
  have lab : (distances P).card ≤ X.card := (card_le_card incl).trans (by omega)
  have lower := cp.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lab 3))
  by_contra! bad
  have boost : X.card^4 < (k*P.card)^4 := Nat.pow_lt_pow_left bad (by decide)
  have scaled := Nat.mul_le_mul_left (k^4) lower
  have high := Nat.mul_lt_mul_of_pos_right (show conicConstant O*k^4<X.card by omega)
    (pow_pos (show 0<X.card by omega) 3)
  nlinarith only [boost,scaled,high]

end
end Erdos132
