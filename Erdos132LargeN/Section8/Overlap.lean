import Section8.Angles

namespace Erdos132
open Finset
noncomputable section
open Classical

private theorem hull_mono {U V : Finset Circle} (h : U ⊆ V) {g} (hg : inHull U g) :
    inHull V g := by
  obtain ⟨j,hj,hg⟩ := hg
  exact ⟨j,hj,Subgroup.closure_mono (show (U:Set Circle) ⊆ V from h) hg⟩

private theorem hull_div {U : Finset Circle} {g h} (hg : inHull U g) (hh : inHull U h) :
    inHull U (g/h) := by
  obtain ⟨j,hj,hg⟩ := hg
  obtain ⟨k,hk,hh⟩ := hh
  refine ⟨j*k,Nat.mul_pos hj hk,?_⟩
  rw [div_pow]
  apply Subgroup.div_mem
  · rw [pow_mul]
    exact Subgroup.pow_mem _ hg k
  · rw [Nat.mul_comm j k,pow_mul]
    exact Subgroup.pow_mem _ hh j

theorem single_ranked (H : EarlierSections) (i : ℕ) : Ranked H {i} := by
  refine ⟨∅,by simp,?_⟩
  intro j hj k hk
  obtain rfl := mem_singleton.mp hj
  obtain rfl := mem_singleton.mp hk
  refine ⟨1,by decide,?_⟩
  simp

private theorem represent {H I J a b} (hi : Rim H I a) (hj : Rim H J b)
    {U : Finset Circle} {i j : ℕ}
    (ri : ∀ x ∈ I, inHull U (H.z x/H.z i))
    (rj : ∀ x ∈ J, inHull U (H.z x/H.z j))
    {t : ℝ} (ht : t ∈ palette H.R H.z I J) :
    ∃ g, inHull U g ∧ t = table a b ((H.z i/H.z j)*g) := by
  obtain ⟨⟨x,y⟩,hm,rfl⟩ := mem_image.mp ht
  obtain ⟨hx,hy⟩ := mem_product.mp hm
  refine ⟨(H.z x/H.z i)/(H.z y/H.z j),hull_div (ri _ hx) (rj _ hy),?_⟩
  dsimp
  rw [hi.radius _ hx,hj.radius _ hy]
  congr 1
  simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

theorem compareTables {H I J P Q a b c e}
    (hi : Rim H I a) (hj : Rim H J b) (hp : Rim H P c) (hq : Rim H Q e)
    (ri : Ranked H I) (rj : Ranked H J) (rp : Ranked H P) (rq : Ranked H Q)
    (neq : (a^2+b^2,a*b) ≠ (c^2+e^2,c*e)) :
    (palette H.R H.z I J ∩ palette H.R H.z P Q).card ≤ H.B := by
  obtain ⟨A,hA,ha⟩ := ri
  obtain ⟨B,hB,hb⟩ := rj
  obtain ⟨C,hC,hc⟩ := rp
  obtain ⟨D,hD,hd⟩ := rq
  let U := (A ∪ B) ∪ (C ∪ D)
  have hU : U.card ≤ 4*H.r := by
    dsimp [U]
    have h1 := card_union_le A B
    have h2 := card_union_le C D
    have h3 := card_union_le (A∪B) (C∪D)
    omega
  obtain ⟨i,him⟩ := hi.nonempty
  obtain ⟨j,hjm⟩ := hj.nonempty
  obtain ⟨p,hpm⟩ := hp.nonempty
  obtain ⟨q,hqm⟩ := hq.nonempty
  apply H.overlap U hU a b c e hi.pos hj.pos hp.pos hq.pos neq
      (H.z i/H.z j) (H.z p/H.z q)
  intro t ht
  obtain ⟨ht1,ht2⟩ := mem_inter.mp ht
  constructor
  · exact represent hi hj (i := i) (j := j)
      (fun x hx => hull_mono (fun y hy => mem_union_left _ (mem_union_left _ hy)) (ha _ hx _ him))
      (fun x hx => hull_mono (fun y hy => mem_union_left _ (mem_union_right _ hy)) (hb _ hx _ hjm))
      ht1
  · exact represent hp hq (i := p) (j := q)
      (fun x hx => hull_mono (fun y hy => mem_union_right _ (mem_union_left _ hy)) (hc _ hx _ hpm))
      (fun x hx => hull_mono (fun y hy => mem_union_right _ (mem_union_right _ hy)) (hd _ hx _ hqm))
      ht2

/-- Positive radii are determined up to order by the table parameters. -/
theorem parameter_rigidity {a b c e : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c) (he : 0<e)
    (h : (a^2+b^2,a*b) = (c^2+e^2,c*e)) : (a=c ∧ b=e) ∨ (a=e ∧ b=c) := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  dsimp at h1 h2
  have hs : (a+b)^2 = (c+e)^2 := by nlinarith only [h1,h2]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with hsum | hneg
  · have hzero : (a-c)*(a-e)=0 := by nlinarith only [h2,congrArg (a*·) hsum]
    rcases mul_eq_zero.mp hzero with h3|h4
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  · linarith

end
end Erdos132
