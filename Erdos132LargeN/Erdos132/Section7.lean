import Erdos132.CommonCentre
import Erdos132.OrderedRadii

namespace Erdos132
open Finset
noncomputable section
open Classical

/-- Earlier-section inputs for §7 on one actual ordered chain. Every central
sample V i belongs to the corresponding consecutive full block of width 2s. -/
structure BlockInputs (P : ℕ → ℂ) (ell n s b k J F : ℕ) (V : ℕ → Finset ℂ) : Prop where
  /-- §3, chain cardinality, block count, and injectivity. -/
  full : b*(2*s) ≤ ell
  ambient : ell ≤ n
  density : n ≤ 72*(b*s)
  injective : Set.InjOn P (range ell : Finset ℕ)
  within : ∀ i < b, V i ⊆ (block (2*s) i).image P
  /-- §3, block range estimate summed over disjoint full blocks. -/
  few : 10000*(blockPairs (range b) (fun i j => ¬admissible V k s i j)).card < b^2
  /-- §3, disjoint full blocks and the perpendicular-bisector bound. -/
  dis : ∀ i < b, ∀ j < b, i≠j → Disjoint (V i) (V j)
  line : ∀ a d : ℂ, a ≠ d →
    (((range b).biUnion V).filter (fun x => dist x a=dist x d)).card ≤ 2
  /-- §5, exceptional locus bound per ambient chain, converted to a block count. -/
  locus : ∀ f : Quad, (∃ z, f.atPoint z≠0) →
    200*F*((range b).filter (fun i => ∃ x ∈ V i, f.atPoint x=0)).card ≤ b
  /-- §3, disjoint blocks have strictly separated intervals of chord directions. -/
  once : ∀ v : ℂ, v ≠ 0 → ((range b).filter (fun i =>
    ∃ x ∈ V i, ∃ y ∈ V i, x-y=v)).card ≤ 1
  /-- §6, the two finite lists and the many distinct images from one observer. -/
  anchors : Anchors V b k s J F

/-- The common-centre subsequence theorem of §7. C is the integer denominator
in the cubed Pach–de Zeeuw two-circle bound. The density denominator is
8·72·4Q²J. The counts, radius positivity and injectivity are exactly those
required by the `chain` and `points` projections of `EarlierSections`. -/
theorem section7 (O : Outside) {P ell n s b k J F V Q C}
    (H : BlockInputs P ell n s b k J F V)
    (hQ : Q=(k*J)^2) (hq : 0<Q) (hJ : 0<J) (large : 4096*Q^19*J<s)
    (two : 4*Q^2*J<s) (budget : 100000*F^4<b) (budget₂ : 200*F^2≤b)
    (pdzRoom : C*k^3*(4*Q^2*J)^4<s)
    (pdz : ∀ (X Y : Finset ℂ) (a d : ℂ) (r t : ℝ), a≠d → 0<r → 0<t →
      Disjoint X Y → X.card=Y.card → (∀ x ∈ X, dist x a=r) →
      (∀ y ∈ Y, dist y d=t) → X.card^4 ≤ C*(lengths X Y).card^3) :
    Nonempty (OrderedRadii P ell n s (8*72*(4*Q^2*J))) := by
  obtain ⟨o,U,sub,sz,assigned⟩ := common_centre O V b k s J Q F C hQ hq hJ large two
    budget budget₂ pdzRoom pdz H.few H.dis H.line H.locus H.once H.anchors
  exact ordered_radii P ell n s b _ 72 (by omega) H.full H.ambient H.density H.injective
    V H.within o U sub sz assigned

end
end Erdos132
