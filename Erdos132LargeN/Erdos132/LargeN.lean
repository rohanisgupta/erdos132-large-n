import Erdos132.Section2
import Section8

namespace Erdos132
open Finset
noncomputable section
open Classical

/-- Every sufficiently large finite set in the Euclidean plane realizes two
distinct distances, each occurring in at most as many unordered pairs as there
are points. The only hypothesis packages the six published geometric,
number-theoretic and additive-combinatorial bounds in Foundation.lean. -/
theorem large_n (O : Outside) :
    ∃ N₀ : ℕ, ∀ X : Finset ℂ, N₀≤X.card → conclusion X := by
  obtain ⟨p⟩ := parameters_exist O
  refine ⟨p.cutoff,?_⟩
  intro X large
  obtain ⟨hJ,hQ,hden,hK,hM,hs,hF,hE⟩ := p.positive
  dsimp only [Parameters.cutoff] at large
  by_contra bad
  obtain ⟨Y,cardY,fail,rank,chain,chainSize⟩ := acute_from_failure O X (by omega) bad
  rw [←cardY] at large
  let b := chain.ell/(2*p.s)
  obtain ⟨blocks,full,density⟩ := full_blocks hs chainSize
    (show 48*p.s*requiredBlocks p.F≤Y.card by omega)
  change requiredBlocks p.F≤b at blocks
  dsimp only [requiredBlocks] at blocks
  have locusSize : locusCutoff O (locusDen p.s p.F)≤Y.card := by omega
  have onLocus (f : Quad) (nz : ∃ z, f.atPoint z≠0) :
      200*p.F*((range chain.ell).filter (fun i => f.atPoint (chain.P i)=0)).card ≤ b := by
    have h := exceptional_locus O chain fail rank (locusDen p.s p.F)
      (by dsimp only [locusDen]; positivity) locusSize f nz
    dsimp only [locusDen] at h
    apply Nat.le_of_mul_le_mul_right (c:=72*p.s) _ (by positivity)
    calc
      _ = 200*p.F*72*p.s*((range chain.ell).filter (fun i => f.atPoint (chain.P i)=0)).card := by ring
      _ ≤ Y.card := h
      _ ≤ 72*(b*p.s) := density
      _ = _ := by ring
  obtain ⟨sampleRoom,productRoom,centreRoom,pdzRoom⟩ := p.sampleRoom
  have inputs := block_inputs chain hs (show 100000<b by omega) p.kLarge p.listRoom
    p.jLarge sampleRoom full density rank onLocus
  obtain ⟨Z⟩ := section7 O inputs p.qEq hQ hJ productRoom centreRoom (by omega) (by omega)
    pdzRoom O.twoCircles.choose_spec.2
  obtain ⟨weight,variation,corner⟩ := polar_budget chain Z
  have occSize : circleCutoff O (occupancyDen p.E p.Q p.J)≤Y.card := by omega
  have occPos : 0<occupancyDen p.E p.Q p.J := by dsimp only [occupancyDen]; positivity
  exact section8 {
    n := Y.card, L := Z.L, m := (distances Y).card, s := p.s
    density := retention p.Q p.J, K := p.K, E := p.E, M := p.M, D := p.D, r := p.r
    B := overlapBound O (4*p.r), H₀ := p.H₀, R := Z.R, z := Z.z
    positive := ⟨by omega,hden,hs,hK,hM⟩
    constants := p.constants, scaleRoom := p.scaleRoom, rankCount := rank
    chain := Z.chain, points := Z.points
    occupancy := radial_occupancy O occPos fail occSize Z chain.mem chain.injective
    weight := weight, variation := variation, corner := corner
    smallDiff := small_differences, overlap := fun _ h => table_overlap O h }

end
end Erdos132
