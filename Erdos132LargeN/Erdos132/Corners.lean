import Erdos132.RowVariation

namespace Erdos132
open Finset
noncomputable section
open Classical

namespace RankTable
variable {L m : ℕ} (H : RankTable L m)

private theorem rectangle_mono {a b c d : ℕ} (ab : a≤b) (bc : b≤c) (cd : c≤d) (lim : d<L) :
    H.atCell b c ≤ H.atCell a d := by
  calc H.atCell b c = H.atCell c b := H.symm .. 
       _ ≤ H.atCell c a := H.left a b c ab bc (by omega)
       _ = H.atCell a c := H.symm ..
       _ ≤ H.atCell a d := H.right a c d (by omega) cd lim

private theorem shift_sum (f : ℕ → ℕ) {w x l u : ℕ} (lo : l≤x) (hi : x+w≤u) :
    (∑ k ∈ range w, f (x+k)) ≤ ∑ j ∈ Ico l u, f j := by
  let g := fun k : ℕ => x+k
  have inc : (range w).image g ⊆ Ico l u := by
    intro p hp
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hp
    have := mem_range.mp hk
    exact mem_Ico.mpr (by dsimp [g]; omega)
  have h := Finset.sum_le_sum_of_subset inc (f:=f)
  rwa [sum_image (fun _ _ _ _ e => Nat.add_left_cancel e)] at h

/-- One disjoint horizontal step budget and one disjoint vertical step budget
for each of w corners. The two coordinates are counted separately in weight. -/
theorem window {w a b : ℕ} (apart : a+3*w≤b) (lim : b+3*w≤L) :
    w*((H.labels (Ico (a+w) (a+2*w)) (Ico (b+w) (b+2*w))).card-1) ≤
      ∑ p ∈ Ico a (a+3*w) ×ˢ Ico b (b+3*w), H.weight p := by
  let A := Ico a (a+3*w)
  let B := Ico b (b+3*w)
  let I := Ico (a+w) (a+2*w)
  let J := Ico (b+w) (b+2*w)
  let h := (H.labels I J).card
  let rf := fun i => ∑ j ∈ B, H.step i j
  let cf := fun j => ∑ i ∈ A, H.step j i
  have path (k) (hk : k∈range w) : h-1 ≤ rf (a+2*w+k)+cf (b+2*w+k) := by
    have kw := mem_range.mp hk
    let i₀ := a+2*w+k
    let i₁ := a+k
    let j₀ := b+k
    let j₁ := b+2*w+k
    have box : H.labels I J ⊆ Icc (H.atCell i₀ j₀) (H.atCell i₁ j₁) := by
      intro t ht
      obtain ⟨⟨i,j⟩,hp,rfl⟩ := mem_image.mp ht
      obtain ⟨hi,hj⟩ := mem_product.mp hp
      obtain ⟨hi,hi'⟩ := mem_Ico.mp hi
      obtain ⟨hj,hj'⟩ := mem_Ico.mp hj
      apply mem_Icc.mpr
      constructor <;> apply H.rectangle_mono <;> dsimp [i₀,i₁,j₀,j₁] at * <;> omega
    have card := card_le_card box
    rw [Nat.card_Icc] at card
    have row := (H.row_range (i:=i₀) (a:=j₀) (b:=j₁) (l:=b) (u:=b+3*w)
      (by dsimp [i₀]; omega) (by dsimp [j₀]; omega) (by dsimp [j₀,j₁]; omega)
      (by dsimp [j₁]; omega) lim).1
    have col := (H.row_range (i:=j₁) (a:=i₁) (b:=i₀) (l:=a) (u:=a+3*w)
      (by dsimp [j₁]; omega) (by dsimp [i₁]; omega) (by dsimp [i₀,i₁]; omega)
      (by dsimp [i₀]; omega) (by omega)).2
    rw [H.symm j₁ i₁,H.symm j₁ i₀] at col
    change h ≤ _ at card
    change H.atCell i₀ j₁ ≤ _ + rf i₀ at row
    change H.atCell i₁ j₁ ≤ _ + cf j₁ at col
    change h-1 ≤ rf i₀+cf j₁
    omega
  have low := sum_floor (range w) _ (h-1) path
  rw [card_range,sum_add_distrib] at low
  have rows := shift_sum rf (w:=w) (x:=a+2*w) (l:=a) (u:=a+3*w) (by omega) (by omega)
  have cols := shift_sum cf (w:=w) (x:=b+2*w) (l:=b) (u:=b+3*w) (by omega) (by omega)
  change w*(h-1) ≤ ∑ p ∈ A ×ˢ B, H.weight p
  simp only [weight,sum_product,sum_add_distrib]
  rw [sum_comm (s:=A) (t:=B) (f:=fun i j => H.step j i)]
  exact low.trans (Nat.add_le_add rows cols)

private theorem pad_eq {w i : ℕ} (hw : 0<w) (hi : 0 < i) (lim : (i+2)*w≤L) :
    pad L w i=Ico ((i-1)*w) ((i-1)*w+3*w) := by
  have e : (i-1)*w+3*w=(i+2)*w := by
    rw [←Nat.add_mul,show i-1+3=i+2 by omega]
  ext x
  rw [e,pad,mem_filter,mem_range,mem_Ico,←Nat.le_div_iff_mul_le hw,←Nat.div_lt_iff_lt_mul hw]
  have ifLt : x/w < i+2 ↔ x<(i+2)*w := Nat.div_lt_iff_lt_mul hw
  omega

private theorem win_block {i w : ℕ} (hi : 0 < i) :
    Ico ((i-1)*w+w) ((i-1)*w+2*w)=block w i := by
  unfold block
  congr 1
  · calc _ = (i-1+1)*w := by ring
         _ = _ := by rw [show i-1+1=i by omega]
  · rw [←Nat.add_mul,show i-1+2=i+1 by omega]

theorem labels_swap (I J : Finset ℕ) : H.labels I J=H.labels J I := by
  ext t
  constructor <;> intro ht <;> obtain ⟨⟨a,b⟩,hp,he⟩ := mem_image.mp ht <;>
    exact mem_image.mpr ⟨(b,a),mem_product.mpr ⟨(mem_product.mp hp).2,(mem_product.mp hp).1⟩,(H.symm b a).trans he⟩

theorem corner {w i j : ℕ} (hw : 0<w) (hi : 0 < i) (hj : 0<j) (ci : (i+2)*w≤L)
    (cj : (j+2)*w≤L) (apart : i+3≤j ∨ j+3 ≤ i) :
    w*((H.labels (block w i) (block w j)).card-1) ≤ ∑ p ∈ pad L w i ×ˢ pad L w j,H.weight p := by
  have ordered {i j : ℕ} (hi : 0 < i) (hj : 0<j) (ci : (i+2)*w≤L) (cj : (j+2)*w≤L) (apart : i+3≤j) := by
    have a : (i-1)*w+3*w≤(j-1)*w := by rw [←Nat.add_mul]; exact Nat.mul_le_mul_right w (by omega)
    have b : (j-1)*w+3*w≤L := by rwa [←Nat.add_mul,show j-1+3=j+2 by omega]
    have h := H.window a b
    rw [win_block hi,win_block hj,←pad_eq hw hi ci,←pad_eq hw hj cj] at h
    exact h
  rcases apart with h|h
  · exact ordered hi hj ci cj h
  · have rev := ordered hj hi cj ci h
    rw [H.labels_swap (block w j) (block w i)] at rev
    apply rev.trans_eq
    simp only [sum_product,weight]
    rw [sum_comm]
    apply sum_congr rfl; intro x _
    apply sum_congr rfl; intro y _
    exact add_comm ..

end RankTable
end
end Erdos132
