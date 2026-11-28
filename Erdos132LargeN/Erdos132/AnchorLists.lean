import Erdos132.ThreeMatches
import Erdos132.Selection

namespace Erdos132
open Finset
noncomputable section
open Classical

/-- Ordered central samples of the §3 acute chain. All three-point areas in one
sample have the same strict sign. Observers in one disjoint block see the other
sample in one common distance order. -/
structure OrderedSamples (V : ℕ → Finset ℂ) (b s : ℕ) where
  point : ℕ → Fin s → ℂ
  card : ∀ i<b, (V i).card=s
  values : ∀ i<b, univ.image (point i)=V i
  orientation : ∀ i<b, ∀ a b' c d e f : Fin s, a<b' → b'<c → d<e → e<f →
    0<area (point i a) (point i b') (point i c)*area (point i d) (point i e) (point i f)
  order : ∀ i<b, ∀ j<b, i≠j →
    (∀ p∈V j, StrictMono (fun l => dist p (point i l))) ∨
    (∀ p∈V j, StrictAnti (fun l => dist p (point i l)))

def pins (A : Finset ℂ) (p : ℂ) := A.image (dist p)
private def matching {s : ℕ} (x y : Fin s → ℝ) (t : Fin 6 → Fin s) :=
  t 0<t 1 ∧ t 1<t 2 ∧ t 3<t 4 ∧ t 4<t 5 ∧ x (t 0)=y (t 3) ∧ x (t 1)=y (t 4) ∧ x (t 2)=y (t 5)

private theorem matches_in_order {s : ℕ} (x y : Fin s → ℝ)
    (ord : StrictMono x ∧ StrictMono y ∨ StrictAnti x ∧ StrictAnti y)
    (many : 3≤(univ.image x ∩ univ.image y).card) : ∃ t, matching x y t := by
  let D := univ.image x ∩ univ.image y
  let vals := D.orderEmbOfCardLe many
  have hv (i : Fin 3) : vals i ∈ D := D.orderEmbOfCardLe_mem many i
  choose! a _ ea using fun i => mem_image.mp (mem_inter.mp (hv i)).1
  choose! b _ eb using fun i => mem_image.mp (mem_inter.mp (hv i)).2
  have h01 : vals 0<vals 1 := vals.strictMono (by decide : (0:Fin 3)<1)
  have h12 : vals 1<vals 2 := vals.strictMono (by decide : (1:Fin 3)<2)
  have aligned (i) : x (a i)=y (b i) := (ea i).trans (eb i).symm
  rcases ord with ⟨sx,sy⟩|⟨sx,sy⟩
  · refine ⟨![a 0,a 1,a 2,b 0,b 1,b 2],?_,?_,?_,?_,aligned 0,aligned 1,aligned 2⟩
    · exact sx.lt_iff_lt.mp (show _ from (ea 0).trans_lt (h01.trans_eq (ea 1).symm))
    · exact sx.lt_iff_lt.mp (show _ from (ea 1).trans_lt (h12.trans_eq (ea 2).symm))
    · exact sy.lt_iff_lt.mp (show _ from (eb 0).trans_lt (h01.trans_eq (eb 1).symm))
    · exact sy.lt_iff_lt.mp (show _ from (eb 1).trans_lt (h12.trans_eq (eb 2).symm))
  · refine ⟨![a 2,a 1,a 0,b 2,b 1,b 0],?_,?_,?_,?_,aligned 2,aligned 1,aligned 0⟩
    · exact sx.lt_iff_lt.mp (show _ from (ea 1).trans_lt (h12.trans_eq (ea 2).symm))
    · exact sx.lt_iff_lt.mp (show _ from (ea 0).trans_lt (h01.trans_eq (ea 1).symm))
    · exact sy.lt_iff_lt.mp (show _ from (eb 1).trans_lt (h12.trans_eq (eb 2).symm))
    · exact sy.lt_iff_lt.mp (show _ from (eb 0).trans_lt (h01.trans_eq (eb 1).symm))

theorem pin_enum {s : ℕ} {f : Fin s → ℂ} {A : Finset ℂ} (h : univ.image f=A) (p : ℂ) :
    pins A p=univ.image (fun i => dist p (f i)) := by rw [pins,←h,image_image]; rfl

/-- §6, the lists depend only on the anchor. A polynomial in the list always
has a point where it is nonzero, including the harmless constant polynomial
attached to motion cases. -/
theorem lists {V b s} (H : OrderedSamples V b s) (hs : 0<s) (i : ℕ) (hi : i<b) :
    ∃ M : Finset Motion, ∃ Z : Finset Quad, M.card ≤ 2*s^6 ∧ Z.card ≤ 2*s^6 ∧
      (∀ f ∈ Z, ∃ z, f.atPoint z≠0) ∧ (1:Motion) ∈ M ∧
      ∀ j<b, i≠j → ∀ p∈V j, ∀ q∈V j, 3≤(pins (V i) p ∩ pins (V i) q).card →
      (∀ f ∈ Z, f.atPoint p≠0) → ∃ g ∈ M, g.act p=q := by
  let a := H.point i
  have rules (t : Fin 6 → Fin s) : ∃ Z : Quad, (∃ x, Z.atPoint x≠0) ∧ ∃ g : Motion,
      ∀ p q : ℂ, matching (fun l => dist p (a l)) (fun l => dist q (a l)) t →
      Z.atPoint p=0 ∨ g.act p=q := by
    by_cases h : t 0<t 1 ∧ t 1<t 2 ∧ t 3<t 4 ∧ t 4<t 5
    · obtain ⟨h1,h2,h3,h4⟩ := h
      have sign := H.orientation i hi _ _ _ _ _ _ h1 h2 h3 h4
      obtain ⟨f,nz,g,eval⟩ := three_matches _ _ _ _ _ _ sign
      exact ⟨f,nz,g,fun p q h => eval p q h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2⟩
    · exact ⟨constantOne,constantOne_nonzero,1,fun p q e => (h ⟨e.1,e.2.1,e.2.2.1,e.2.2.2.1⟩).elim⟩
  choose Z nz g rule using rules
  let I : Finset (Fin 6 → Fin s) := univ
  have ci : I.card=s^6 := by simp [I]
  refine ⟨insert 1 (I.image g),I.image Z,?_,?_,?_,mem_insert_self ..,?_⟩
  · have c := card_insert_le (1:Motion) (I.image g)
    have u := card_image_le (s:=I) (f:=g)
    have pos : 0<s^6 := by positivity
    omega
  · have u := card_image_le (s:=I) (f:=Z); omega
  · intro f hf; obtain ⟨t,_,rfl⟩ := mem_image.mp hf; exact nz t
  · intro j hj hn p hp q hq many clean
    rw [pin_enum (H.values i hi),pin_enum (H.values i hi)] at many
    have ord := H.order i hi j hj hn
    have h := matches_in_order (fun l => dist p (a l)) (fun l => dist q (a l))
      (ord.elim (fun m => Or.inl ⟨m p hp,m q hq⟩) (fun m => Or.inr ⟨m p hp,m q hq⟩)) many
    obtain ⟨t,ht⟩ := h
    exact ⟨g t,mem_insert_of_mem (mem_image_of_mem g (mem_univ t)),
      (rule t p q ht).resolve_left (clean (Z t) (mem_image_of_mem Z (mem_univ t)))⟩

end
end Erdos132
