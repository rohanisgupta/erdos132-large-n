import Erdos132.EarlyBudget
import Erdos132.Section6

namespace Erdos132
open Finset
open scoped Pointwise ComplexConjugate
noncomputable section
open Classical

/-- Supply all of §7's block hypotheses. The one remaining geometric input
here is the ambient exceptional-locus estimate of §5. -/
theorem block_inputs {X} (H : AcuteChain X) {s b k J F : ℕ} (hs : 0<s) (hb : 100000<b)
    (hk : 10^12≤k) (hF : 2*s^6≤F) (hJ : k+1≤J) (big : 2*J^2<s)
    (full : b*(2*s)≤H.ell) (density : X.card≤72*(b*s))
    (rank : 2*(distances X).card≤X.card)
    (locus : ∀ f : Quad, (∃ z, f.atPoint z≠0) →
      200*F*((range H.ell).filter (fun i => f.atPoint (H.P i)=0)).card≤b) :
    BlockInputs H.P H.ell X.card s b k J F (central H.P s) := by
  obtain ⟨samples⟩ := sample_order H s b full
  exact ⟨full,H.length_le,density,H.injective,fun i _ => central_within _ _ _,
    early_budget H s b k hs hb hk full density rank,
    fun _ hi _ hj => central_disjoint H hi hj full,central_bisector H s b full,
    fun f nf => (Nat.mul_le_mul_left _ (hit_indices H s b full f)).trans (locus f nf),
    chord_once H s b full,section6 samples hs hF hJ big⟩

theorem sq_polar (o : ℂ) (a b : ℝ) (ha : 0<a) (hb : 0<b) (z w : Circle) :
    sqDist (o+(a:ℂ)*(z:ℂ)) (o+(b:ℂ)*(w:ℂ))=table a b (z/w) := by
  have translate (p q : ℂ) : sqDist (o+p) (o+q)=sqDist p q := by simp [sqDist]
  rw [translate,sq_formula]
  simp [table,div_eq_mul_inv,Circle.coe_inv_eq_conj,Complex.mul_re,Complex.mul_im,
    abs_of_pos ha,abs_of_pos hb]
  ring

/-- The row weights and the padded-corner inequality for the particular
subsequence and actual polar palettes that occur in §8. -/
theorem polar_budget {X} (H : AcuteChain X) {n s density} (Y : OrderedRadii H.P H.ell n s density) :
    ∃ weight : ℕ × ℕ → ℕ, (∑ p ∈ range Y.L ×ˢ range Y.L, weight p) ≤ 4*Y.L*(distances X).card ∧
      ∀ w i j, 0<w → 0 < i → 0<j → (i+2)*w≤Y.L → (j+2)*w≤Y.L → (i+3≤j ∨ j+3 ≤ i) →
      w*((palette Y.R Y.z (block w i) (block w j)).card-1) ≤
        ∑ p ∈ pad Y.L w i ×ˢ pad Y.L w j,weight p := by
  let T := H.subseq Y.idx Y.ordered Y.inside
  refine ⟨T.tableOf.weight,T.tableOf.variation,?_⟩
  intro w i j hw hi hj ci cj apart
  have incl {i : ℕ} (c : (i+2)*w≤Y.L) : block w i ⊆ range T.ell :=
    block_in ((Nat.mul_le_mul_right w (show i+1 ≤ i+2 by omega)).trans c)
  have sub : palette Y.R Y.z (block w i) (block w j) ⊆
      sqLengths ((block w i).image T.P) ((block w j).image T.P) := by
    intro t ht
    obtain ⟨⟨a,b⟩,hp,eq⟩ := mem_image.mp ht
    obtain ⟨hai,hbj⟩ := mem_product.mp hp
    have ha : a<Y.L := mem_range.mp (incl ci hai)
    have hb : b<Y.L := mem_range.mp (incl cj hbj)
    have val := sq_mem (mem_image_of_mem T.P hai) (mem_image_of_mem T.P hbj)
    change sqDist (H.P (Y.idx a)) (H.P (Y.idx b)) ∈ _ at val
    rw [Y.polar a ha,Y.polar b hb,sq_polar _ _ _ (Y.points.1 a ha) (Y.points.1 b hb)] at val
    exact eq ▸ val
  have le := card_le_card sub
  rw [sq_image] at le
  have size := le.trans card_image_le
  rw [←rank_labels T (incl ci) (incl cj)] at size
  exact (Nat.mul_le_mul_left w (Nat.sub_le_sub_right size 1)).trans (T.tableOf.corner hw hi hj ci cj apart)

end
end Erdos132
