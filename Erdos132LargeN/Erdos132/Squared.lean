import Erdos132.TableOverlap
import Erdos132.Rank
import Section8.Angles

namespace Erdos132
open Finset
open scoped Pointwise ComplexConjugate
noncomputable section
open Classical

def sqDist (x y : ℂ) := (dist x y)^2
def sqLengths (X Y : Finset ℂ) := (X ×ˢ Y).image fun p => sqDist p.1 p.2
def pinned (Q : Finset ℂ) (p : ℂ) := Q.image (sqDist p)
def pairSq (p : Sym2 ℂ) := (pairLength p)^2
def sqMult (X : Finset ℂ) (t : ℝ) := (X.sym2.filter (fun p => pairSq p=t)).card
@[simp] theorem pairSq_mk (a b : ℂ) : pairSq s(a,b) = sqDist a b := rfl
theorem sq_formula (p z : ℂ) :
    sqDist p z=‖p‖^2+‖z‖^2-2*(conj p*z).re := by
  rw [sqDist,dist_eq_norm,Complex.sq_norm,Complex.normSq_sub,←Complex.sq_norm,←Complex.sq_norm]
  simp [Complex.mul_re]

theorem same_re {z w : ℂ} (re : z.re=w.re) (norm : ‖z‖=‖w‖) : z=w ∨ z=conj w := by
  have h := congrArg (fun x : ℝ => x^2) norm
  simp only [Complex.sq_norm,Complex.normSq_apply] at h
  have hh : z.im^2=w.im^2 := by rw [re] at h; nlinarith only [h]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with hy|hy
  · exact Or.inl (Complex.ext re hy)
  · exact Or.inr (Complex.ext re hy)

theorem circle_degree (S : Finset ℂ) (R : ℝ) (rad : ∀ x ∈ S, ‖x‖=R) (p : ℂ) (hp : p≠0) (t : ℝ) :
    (S.filter (fun x => sqDist p x=t)).card ≤ 2 := by
  let D := S.filter fun x => sqDist p x=t
  by_cases ne : D.Nonempty
  · obtain ⟨y,hy⟩ := ne
    have hy' := mem_filter.mp hy
    have hcp : conj p≠0 := by simpa using hp
    have sub : D ⊆ {y,conj (conj p*y)/conj p} := by
      intro x hx
      obtain ⟨hx,he⟩ := mem_filter.mp hx
      have eq := he.trans hy'.2.symm
      rw [sq_formula,sq_formula,rad x hx,rad y hy'.1] at eq
      rcases same_re (show (conj p*x).re=(conj p*y).re by linarith)
        (show ‖conj p*x‖=‖conj p*y‖ by simp [rad x hx,rad y hy'.1]) with h|h
      · exact mem_insert_self .. |> fun hh => (mul_left_cancel₀ hcp h).symm ▸ hh
      · exact mem_insert_of_mem (mem_singleton.mpr ((eq_div_iff hcp).mpr (by rwa [mul_comm])))
    exact (card_le_card sub).trans card_le_two
  · rw [not_nonempty_iff_eq_empty] at ne
    change D.card ≤ 2
    simp [ne]

theorem circle_pins (S : Finset ℂ) (R : ℝ) (rad : ∀ x ∈ S, ‖x‖=R) (p : ℂ) (hp : p≠0) :
    S.card ≤ (pinned S p).card*2 := fiber_bound S _ 2 (fun t _ => circle_degree S R rad p hp t)

theorem sq_mem {X Y : Finset ℂ} {a b : ℂ} (ha : a ∈ X) (hb : b ∈ Y) :
    sqDist a b ∈ sqLengths X Y := mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩

/-- Exactly the §3 facts about a failure needed for circle occupancy. The
palette includes zero. The exceptional label D is the squared diameter. -/
structure FailureCounts (X : Finset ℂ) : Prop where
  count : (sqLengths X X).card ≤ X.card
  popular : ∃ D : ℝ, ∀ t ∈ sqLengths X X, t≠0 → t≠D → X.card<sqMult X t

theorem counts_similarity {X : Finset ℂ} (hX : FailureCounts X) (f : ℂ → ℂ) (c : ℝ)
    (_hc : 0<c) (inj : Function.Injective f) (scale : ∀ p q, sqDist (f p) (f q)=c*sqDist p q) :
    FailureCounts (X.image f) := by
  have spec : sqLengths (X.image f) (X.image f)=(sqLengths X X).image (c*·) := by
    ext t
    constructor
    · intro ht
      obtain ⟨⟨p,q⟩,hm,eq⟩ := mem_image.mp ht
      obtain ⟨hp,hq⟩ := mem_product.mp hm
      obtain ⟨x,hx,ex⟩ := mem_image.mp hp
      obtain ⟨y,hy,ey⟩ := mem_image.mp hq
      change f x=p at ex
      change f y=q at ey
      change sqDist p q=t at eq
      exact mem_image.mpr ⟨_,sq_mem hx hy,(scale x y).symm.trans (by rwa [ex,ey])⟩
    · intro ht
      obtain ⟨s,hs,eq⟩ := mem_image.mp ht
      obtain ⟨⟨p,q⟩,hp,ep⟩ := mem_image.mp hs
      change sqDist p q=s at ep
      change c*s=t at eq
      rw [←eq,←ep,←scale]
      exact sq_mem (mem_image_of_mem f (mem_product.mp hp).1) (mem_image_of_mem f (mem_product.mp hp).2)
  have cx := card_image_of_injective X inj
  refine ⟨by rw [spec,cx]; exact card_image_le.trans hX.count,?_⟩
  obtain ⟨D,pop⟩ := hX.popular
  refine ⟨c*D,?_⟩
  intro t ht h0 hd
  rw [spec] at ht
  obtain ⟨d,hd',rfl⟩ := mem_image.mp ht
  have h := pop d hd' (fun he => h0 (by simp [he])) (fun he => hd (by rw [he]))
  rw [cx]
  apply h.trans_le
  apply card_le_card_of_injOn (Sym2.map f)
  · intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    apply mem_filter.mpr
    refine ⟨by rw [sym2_image]; exact mem_image_of_mem _ hp,?_⟩
    have hs : pairSq (Sym2.map f p)=c*pairSq p := p.ind (fun x y => scale x y)
    rw [hs,he]
  · exact (Sym2.map.injective inj).injOn

def phase (x : ℂ) := Circle.exp (Complex.arg x)
theorem phase_eq {x : ℂ} (h : ‖x‖=1) : (phase x:ℂ)=x := by
  simpa [phase,h] using Complex.norm_mul_exp_arg_mul_I x

def unitRim (X : Finset ℂ) := X.filter fun p => ‖p‖=1

theorem rim_rank (X : Finset ℂ) (fail : FailureCounts X) (k : ℕ)
    (large : X.card ≤ k*(unitRim X).card) (base : (1:ℂ) ∈ unitRim X) :
    ∃ U : Finset Circle, U.card ≤ 2*(2*k)^2 ∧ ∀ p ∈ unitRim X, inHull U (phase p) := by
  let Q := unitRim X
  let A := Q.image phase
  have val {p} (hp : p ∈ Q) := phase_eq (mem_filter.mp hp).2
  have ca : A.card=Q.card := card_image_of_injOn (by
    intro x hx y hy he
    exact (val hx).symm.trans ((congrArg Subtype.val he).trans (val hy)))
  have baseA : (1:Circle) ∈ A := by
    have h : phase 1=1 := Circle.ext (val base)
    exact h ▸ mem_image_of_mem phase base
  have cp {x y : Circle} : table 1 1 (x/y)=sqDist (x:ℂ) (y:ℂ) := by
    rw [sq_formula]
    simp [table,div_eq_mul_inv,Circle.coe_inv_eq_conj,Complex.mul_re]
  have bound : (A/A).card ≤ (sqLengths X X).card*2 := by
    have ct := phase_card_le_twice_image (1:ℝ) 1 (by norm_num) (by norm_num) (A/A)
    apply ct.trans (Nat.mul_le_mul_right 2 (card_le_card _))
    intro t ht
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
    obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_div.mp hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
    rw [cp,val hp,val hq]
    exact sq_mem (mem_filter.mp hp).1 (mem_filter.mp hq).1
  have small : (A/A).card ≤ (2*k)*A.card := by rw [ca]; nlinarith only [bound,fail.count,large]
  obtain ⟨U,hU,sp⟩ := small_differences A (2*k) ⟨1,baseA⟩ small
  exact ⟨U,hU,fun p hp => by simpa using sp (phase p) (mem_image_of_mem phase hp) 1 baseA⟩

end
end Erdos132
