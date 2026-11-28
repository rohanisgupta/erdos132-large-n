import Section8.Counting
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Data.Finset.Sym

namespace Erdos132
open Finset
open scoped Pointwise
noncomputable section
open Classical

/-- The plane is the complex plane with its Euclidean metric. -/
def lengths (A B : Finset ℂ) := (A ×ˢ B).image fun p => dist p.1 p.2
def distances (X : Finset ℂ) := (lengths X X).erase 0
def pairLength : Sym2 ℂ → ℝ := Sym2.lift ⟨dist,dist_comm⟩
def mult (X : Finset ℂ) (d : ℝ) := (X.sym2.filter (pairLength · = d)).card
def conclusion (X : Finset ℂ) : Prop :=
  ∃ d ∈ distances X, ∃ e ∈ distances X, d ≠ e ∧ mult X d ≤ X.card ∧ mult X e ≤ X.card
def layer (X : Finset ℂ) := X.filter fun p => p ∈ (convexHull ℝ (X : Set ℂ)).extremePoints ℝ

structure Motion where
  rot : Circle
  shift : ℂ
deriving DecidableEq

namespace Motion
@[ext] theorem ext' {a b : Motion} (h : a.rot = b.rot) (k : a.shift = b.shift) : a=b := by
  cases a; cases b; simp_all
instance : One Motion := ⟨⟨1,0⟩⟩
instance : Mul Motion := ⟨fun a b => ⟨a.rot*b.rot,(a.rot:ℂ)*b.shift+a.shift⟩⟩
instance : Inv Motion := ⟨fun a => ⟨a.rot⁻¹,-((a.rot⁻¹:Circle):ℂ)*a.shift⟩⟩
@[simp] theorem rot_one : (1:Motion).rot=1 := rfl
@[simp] theorem shift_one : (1:Motion).shift=0 := rfl
@[simp] theorem rot_mul (a b : Motion) : (a*b).rot=a.rot*b.rot := rfl
@[simp] theorem shift_mul (a b : Motion) : (a*b).shift=(a.rot:ℂ)*b.shift+a.shift := rfl
@[simp] theorem rot_inv (a : Motion) : a⁻¹.rot=a.rot⁻¹ := rfl
@[simp] theorem shift_inv (a : Motion) : a⁻¹.shift= -((a.rot:ℂ)⁻¹)*a.shift := rfl
instance : Group Motion where
  mul_assoc a b c := by ext1 <;> simp [mul_assoc]; ring
  one_mul a := by ext1 <;> simp
  mul_one a := by ext1 <;> simp
  inv_mul_cancel a := by ext1 <;> simp
def act (a : Motion) (p : ℂ) := (a.rot:ℂ)*p+a.shift
@[simp] theorem act_one (p : ℂ) : act 1 p=p := by simp [act]
@[simp] theorem act_mul (a b : Motion) (p : ℂ) : act (a*b) p=act a (act b p) := by
  simp [act]; ring
@[simp] theorem act_inv_act (a : Motion) (p : ℂ) : act a⁻¹ (act a p)=p := by
  rw [←act_mul,inv_mul_cancel,act_one]
@[simp] theorem act_act_inv (a : Motion) (p : ℂ) : act a (act a⁻¹ p)=p := by
  rw [←act_mul,mul_inv_cancel,act_one]
@[simp] theorem dist_act (a : Motion) (p q : ℂ) : dist (act a p) (act a q)=dist p q := by
  simp [act,dist_eq_norm,←mul_sub]
end Motion

/-- Real polynomials of total degree at most two on the plane, in a fixed monomial basis. -/
structure Quad where
  (xx xy yy x y k : ℝ)
deriving DecidableEq
def Quad.atPoint (f : Quad) (p : ℂ) :=
  f.xx*p.re^2 + f.xy*p.re*p.im + f.yy*p.im^2 + f.x*p.re + f.y*p.im + f.k
def Quad.hasLine (f : Quad) : Prop := ∃ o v : ℂ, v ≠ 0 ∧ ∀ t : ℝ, f.atPoint (o+t*v)=0
def Quad.hasCircle (f : Quad) : Prop :=
  ∃ o : ℂ, ∃ R : ℝ, 0<R ∧ ∀ p : ℂ, dist p o=R → f.atPoint p=0

/-- A rational-rank bound using multiplicative generators up to torsion. -/
def finiteRankCover {G : Type*} [CommGroup G] (U : Finset G) (g : G) : Prop :=
  ∃ j : ℕ, 0<j ∧ g^j ∈ Subgroup.closure (U : Set G)

/-- Only published inputs used by the large-order argument. Plünnecke–Ruzsa
is already a theorem in mathlib. The distance estimates are given in their
cubed, integer-denominator form, equivalent up to the unspecified constant. -/
structure Outside : Prop where
  /-- Hopf–Pannwitz (1934), Aufgabe 167. A largest planar distance has at most n
  unordered pairs. See Clemen–Dumitrescu–Liu §1.1, arXiv:2505.04283. -/
  diameter : ∀ (X : Finset ℂ) (d : ℝ), d ∈ distances X →
    (∀ t ∈ distances X, t ≤ d) → mult X d ≤ X.card
  /-- Clemen–Dumitrescu–Liu, Theorem 1.3, arXiv:2505.04283. If 3(a+b)/2 ≤ n,
  the second largest distinct distance occurs at most n times. This is the
  branch of their minimum-of-three bound used in the proof. -/
  layers : ∀ (X : Finset ℂ) (d e : ℝ), d ∈ distances X → e ∈ distances X →
    d<e → (∀ t ∈ distances X, t ≤ d ∨ t=e) →
    3*((layer X).card+(layer (X \ layer X)).card) ≤ 2*X.card → mult X d ≤ X.card
  /-- Evertse–Schlickewei–Schmidt, Theorem 1.1, arXiv:math/0409604, specialized
  to C. For fixed q>0 and rank bound r the number of nondegenerate solutions to
  sum aᵢxᵢ=1 is bounded uniformly in the nonzero coefficients and generators. -/
  units : ∀ q r : ℕ, 0<q → ∃ bound : ℕ, ∀ (a : Fin q → ℂˣ)
    (U T : Finset (Fin q → ℂˣ)), U.card ≤ r →
    (∀ x ∈ T, finiteRankCover U x ∧ (∑ i, (a i:ℂ)*(x i:ℂ))=1 ∧
      ∀ I : Finset (Fin q), I.Nonempty → (∑ i ∈ I, (a i:ℂ)*(x i:ℂ))≠0) →
    T.card ≤ bound
  /-- Pach–de Zeeuw, Theorem 1.1, arXiv:1308.0177. For t≥2 points on a real
  degree-at-most-two curve containing no line or circle, t⁴ ≤ C times the
  cube of the number of distinct positive distances, uniformly in the curve. -/
  singleConic : ∃ C : ℕ, 0<C ∧ ∀ (f : Quad) (X : Finset ℂ), 2 ≤ X.card →
    ¬f.hasLine → ¬f.hasCircle → (∀ p ∈ X, f.atPoint p=0) →
    X.card^4 ≤ C*(distances X).card^3
  /-- Pach–de Zeeuw, Theorem 1.2, arXiv:1308.0177. Two disjoint t-point samples
  on positive-radius circles with different centres determine at least c t^(4/3)
  cross-distances for an absolute c>0. -/
  twoCircles : ∃ C : ℕ, 0<C ∧ ∀ (A B : Finset ℂ) (o p : ℂ) (R T : ℝ),
    o≠p → 0<R → 0<T → Disjoint A B → A.card=B.card →
    (∀ a ∈ A, dist a o=R) → (∀ b ∈ B, dist b p=T) → A.card^4 ≤ C*(lengths A B).card^3
  /-- Tao, Proposition 4.5 and its proof, arXiv:math/0601431. In the discrete
  direct-motion group, |AA⁻¹| ≤ Q|A| gives the symmetric popular set U with
  |U| ≥ |A|/(2Q) and |AUʲA⁻¹| ≤ 2ʲQ^(2j+1)|A|. Members of U satisfy the
  displayed popularity inequality, written by counting right translates in A. -/
  popular : ∀ (A : Finset Motion) (Q : ℕ), A.Nonempty → 0<Q →
    (A*A⁻¹).card ≤ Q*A.card → ∃ U : Finset Motion, U⁻¹=U ∧ A.card ≤ 2*Q*U.card ∧
    (∀ u ∈ U, A.card < 2*Q*(A.filter (fun a => a*u ∈ A)).card) ∧
    (∀ j : ℕ, 0<j → (A*U^j*A⁻¹).card ≤ 2^j*Q^(2*j+1)*A.card)

end
end Erdos132
