import Erdos132.Squared
import Erdos132.Blocks

namespace Erdos132
open Finset
noncomputable section
open Classical

/-- Each positive squared distance has degree at most two on a circle. Each
unordered edge accounts for two directed edges. -/
theorem circle_mult (Q : Finset ℂ) (unit : ∀ x ∈ Q, ‖x‖=1) (t : ℝ) (ht : t≠0) :
    sqMult Q t ≤ Q.card := by
  let P := Q.sym2.filter (pairSq · = t)
  let E := blockPairs Q (fun x y => sqDist x y=t)
  have upper : E.card ≤ Q.card*2 := (rows_count Q _).le.trans (sum_cap Q _ _ (fun x hx =>
    circle_degree Q _ unit x (by intro hz; have := unit x hx; simp [hz] at this) t))
  have both (e) (he : e ∈ P) : 2 ≤ (E.filter (fun p => Sym2.mk p=e)).card := by
    induction e using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨hm,eq⟩ := mem_filter.mp he
      obtain ⟨hx,hy⟩ := mk_mem_sym2_iff.mp hm
      change sqDist x y=t at eq
      have neq : x≠y := by intro h; exact ht (by rw [←eq,h]; simp [sqDist])
      have sub : {(x,y),(y,x)} ⊆ E.filter (fun p => Sym2.mk p=s(x,y)) := by
        intro p hp
        simp only [mem_insert,mem_singleton] at hp
        rcases hp with rfl|rfl
        · exact mem_filter.mpr ⟨mem_blockPairs.mpr ⟨mem_product.mpr ⟨hx,hy⟩,eq⟩,rfl⟩
        · exact mem_filter.mpr ⟨mem_blockPairs.mpr ⟨mem_product.mpr ⟨hy,hx⟩,by simpa [sqDist,dist_comm] using eq⟩,
            Sym2.eq_swap⟩
      simpa [neq] using card_le_card sub
  have cnt := card_eq_sum_card_fiberwise (s:=E) (t:=P) (f:=Sym2.mk) (by
    rintro ⟨x,y⟩ hp
    obtain ⟨hm,he⟩ := mem_blockPairs.mp hp
    exact mem_filter.mpr ⟨mk_mem_sym2_iff.mpr (mem_product.mp hm),he⟩)
  have low := sum_floor P _ _ both
  change P.card ≤ Q.card
  omega

private theorem sum_mult (X : Finset ℂ) (D : Finset ℝ) :
    ∑ t ∈ D, sqMult X t=(X.sym2.filter (fun e => pairSq e ∈ D)).card := by
  let P := X.sym2.filter fun e => pairSq e ∈ D
  have cnt := card_eq_sum_card_fiberwise (s:=P) (t:=D) (f:=pairSq) (fun e he => (mem_filter.mp he).2)
  rw [cnt]
  apply sum_congr rfl
  intro t ht
  apply congrArg card
  ext e
  simp [P,ht,and_assoc,and_left_comm]
  intro _ he; rwa [he]

/-- Compare the pairs required by popular chord labels against circle pairs
and neighbours of nonzero off-circle points. The squared label 1 is excluded
because it can join the centre to the rim. -/
theorem ambient_chords {X : Finset ℂ} (fail : FailureCounts X) {H : ℕ}
    (degree : ∀ p ∈ X, p≠0 → ‖p‖≠1 →
      (X.filter (fun y => sqDist p y ∈ sqLengths (unitRim X) (unitRim X))).card ≤ H)
    (base : (1:ℂ) ∈ unitRim X) : (unitRim X).card ≤ 2*(H+3) := by
  let Q := unitRim X
  have unit (q) (hq : q∈Q) := (mem_filter.mp hq).2
  have sQ : Q ⊆ X := filter_subset ..
  obtain ⟨δ,pop⟩ := fail.popular
  let S := sqLengths Q Q
  let exclusions : Finset ℝ := {0,1,δ}
  let D := S \ exclusions
  have sS : S ⊆ sqLengths X X := image_subset_image (product_subset_product sQ sQ)
  have fpop (t) (ht : t∈D) : X.card<sqMult X t := by
    obtain ⟨ht,ne⟩ := mem_sdiff.mp ht
    exact pop t (sS ht) (fun h => ne (by simp [exclusions,h])) (fun h => ne (by simp [exclusions,h]))
  have lo := sum_floor D (sqMult X) (X.card+1) fpop
  rw [sum_mult] at lo
  let In := Q.sym2.filter fun e => pairSq e ∈ D
  have inn : In.card ≤ Q.card*D.card := by
    rw [Nat.mul_comm,←sum_mult]
    apply sum_cap
    intro t ht
    exact circle_mult Q unit t (fun he => (mem_sdiff.mp ht).2 (by simp [exclusions,he]))
  let Out := (X \ Q).erase 0
  let nb := fun p => X.filter fun y => sqDist p y ∈ S
  let star := fun p : ℂ => (nb p).image (fun y => s(p,y))
  have out : (Out.biUnion star).card ≤ (X.card-Q.card)*H := by
    have c := card_biUnion_le (s:=Out) (t:=star)
    have h := sum_cap Out (fun p => (star p).card) H (by
      intro p hp
      obtain ⟨nz,hm⟩ := mem_erase.mp hp
      obtain ⟨hx,hn⟩ := mem_sdiff.mp hm
      exact card_image_le.trans (degree p hx nz (fun h => hn (mem_filter.mpr ⟨hx,h⟩))))
    apply (c.trans h).trans
    apply Nat.mul_le_mul_right
    exact (card_le_card (erase_subset ..)).trans_eq (card_sdiff sQ)
  have cover : X.sym2.filter (fun e => pairSq e ∈ D) ⊆ In ∪ Out.biUnion star := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨mem,lab⟩ := mem_filter.mp he
      obtain ⟨hx,hy⟩ := mk_mem_sym2_iff.mp mem
      change sqDist x y ∈ D at lab
      have useStar {u v : ℂ} (hu : u∈X) (hv : v∈X) (lab : sqDist u v ∈ D) (no : u∉Q) (nz : u≠0) :
          s(u,v) ∈ Out.biUnion star :=
        mem_biUnion.mpr ⟨u,mem_erase.mpr ⟨nz,mem_sdiff.mpr ⟨hu,no⟩⟩,
          mem_image_of_mem _ (mem_filter.mpr ⟨hv,(mem_sdiff.mp lab).1⟩)⟩
      have flip : sqDist y x ∈ D := by simpa only [sqDist,dist_comm y x] using lab
      have zero {u v : ℂ} (hu : u=0) (hv : v∈Q) (lab : sqDist u v ∈ D) : False := by
        have eq : sqDist u v=1 := by simp [sqDist,hu,unit _ hv]
        exact (mem_sdiff.mp lab).2 (by simp [exclusions,eq])
      by_cases xq : x∈Q
      · by_cases yq : y∈Q
        · exact mem_union_left _ (mem_filter.mpr ⟨mk_mem_sym2_iff.mpr ⟨xq,yq⟩,lab⟩)
        · exact mem_union_right _ (Sym2.eq_swap ▸ useStar hy hx flip yq (fun h => zero h xq flip))
      · by_cases xz : x=0
        · have yn : y≠0 := by
            intro yz
            exact (mem_sdiff.mp lab).2 (by simp [exclusions,sqDist,xz,yz])
          exact mem_union_right _ (Sym2.eq_swap ▸ useStar hy hx flip (fun h => zero xz h lab) yn)
        · exact mem_union_right _ (useStar hx hy lab xq xz)
  have bound := (card_le_card cover).trans (card_union_le ..)
  have popularCount : D.card ≤ H := by
    apply Nat.le_of_not_gt
    intro h
    have hc := card_le_card sQ
    have arithmetic := Nat.mul_le_mul_left (X.card-Q.card) h.le
    have ex : X.card=X.card-Q.card+Q.card := by omega
    nlinarith only [lo,bound,inn,out,arithmetic,congrArg (fun a => a*D.card) ex,h,Nat.zero_le H]
  have sq := circle_pins Q 1 unit 1 one_ne_zero
  have sub : pinned Q 1 ⊆ S := by
    intro t ht; obtain ⟨q,hq,rfl⟩ := mem_image.mp ht; exact sq_mem base hq
  have cs := card_le_card_sdiff_add_card (s:=S) (t:=exclusions)
  have ce : exclusions.card≤3 := card_le_three
  change S.card ≤ D.card+exclusions.card at cs
  have cp := card_le_card sub
  change Q.card ≤ _
  omega

end
end Erdos132
