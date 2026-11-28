import Erdos132.Section5

namespace Erdos132
noncomputable section

/-- Reciprocal density of the common-centre sequence produced in §7. -/
def retention (Q J : ℕ) : ℕ := 8*72*(4*Q^2*J)

/-- Numeric choices used by the sections. They depend on the outside bounds alone. -/
structure Parameters (O : Outside) where
  (k J Q K E M D r H₀ s F : ℕ)
  kLarge : 10^12≤k
  jLarge : k+1≤J
  qEq : Q=(k*J)^2
  positive : 0<J ∧ 0<Q ∧ 0<retention Q J ∧ 0<K ∧ 0<M ∧ 0<s ∧ 0<F ∧ 0<E
  constants : 10^6*retention Q J≤K ∧ E=100*K ∧ 8*K*(2*E)<M ∧
    2*E≤D ∧ 4*M≤D ∧ 2*((2*K*D)^2)^2≤r
  scaleRoom : 100*overlapBound O (4*r)*M^4<H₀ ∧ 100*H₀*retention Q J<s
  sampleRoom : 2*J^2<s ∧ 4096*Q^19*J<s ∧ 4*Q^2*J<s ∧
    circleConstant O*k^3*(4*Q^2*J)^4<s
  listRoom : 2*s^6≤F

/-- Choose the rank and overlap bound before the sample width. Thus no unknown
constant depends on the size of the eventual planar set. -/
theorem parameters_exist (O : Outside) : Nonempty (Parameters O) := by
  let k : ℕ := 10^12
  let J := k+2
  let Q := (k*J)^2
  let den := retention Q J
  let K := 10^6*den
  let E := 100*K
  let M := 8*K*(2*E)+1
  let D := 2*E+4*M
  let r := 2*((2*K*D)^2)^2
  let H₀ := 100*overlapBound O (4*r)*M^4+1
  let s := 2*J^2 + 4096*Q^19*J + 4*Q^2*J + circleConstant O*k^3*(4*Q^2*J)^4 +
    100*H₀*den + 1
  let F := 2*s^6
  have hk : 0<k := by decide
  have hj : 0<J := by dsimp only [J]; omega
  have hq : 0<Q := pow_pos (Nat.mul_pos hk hj) _
  have hd : 0<den := by dsimp only [den,retention]; positivity
  have hK : 0<K := Nat.mul_pos (by decide) hd
  have hE : 0<E := Nat.mul_pos (by decide) hK
  have hM : 0<M := Nat.zero_lt_succ _
  have hs : 0<s := Nat.zero_lt_succ _
  have hF : 0<F := Nat.mul_pos (by decide) (pow_pos hs _)
  refine ⟨⟨k,J,Q,K,E,M,D,r,H₀,s,F,le_rfl,?_,rfl,⟨hj,hq,hd,hK,hM,hs,hF,hE⟩,
    ⟨le_rfl,rfl,Nat.lt_succ_self _,Nat.le_add_right _ _,Nat.le_add_left _ _,le_rfl⟩,
    ⟨Nat.lt_succ_self _,?_⟩,?_,le_rfl⟩⟩
  · dsimp only [J]; omega
  · change 100*H₀*den < _
    dsimp only [s]; omega
  · dsimp only [s]; omega

/-- Lower bound on the number of full blocks, covering both counting budgets. -/
def requiredBlocks (F : ℕ) := 100001+100000*F^4+200*F^2
def locusDen (s F : ℕ) := 200*F*72*s
def occupancyDen (E Q J : ℕ) := 4000000*(2*E)*retention Q J

/-- A symbolic ambient threshold for a fixed valid selection of parameters. -/
def Parameters.cutoff {O} (p : Parameters O) : ℕ :=
  5 + 48*p.s*requiredBlocks p.F + locusCutoff O (locusDen p.s p.F) +
    circleCutoff O (occupancyDen p.E p.Q p.J)

/-- Floor division leaves enough blocks both for the counting budgets and
for converting ambient point-density bounds to block-density bounds. -/
theorem full_blocks {n ell s F : ℕ} (hs : 0<s) (chain : n≤24*ell)
    (large : 48*s*requiredBlocks F≤n) :
    let b := ell/(2*s)
    requiredBlocks F≤b ∧ b*(2*s)≤ell ∧ n≤72*(b*s) := by
  let b := ell/(2*s)
  have width : 0<2*s := by positivity
  have lower : requiredBlocks F≤b := (Nat.le_div_iff_mul_le width).mpr (by
    nlinarith only [large,chain])
  have left := Nat.div_mul_le_self ell (2*s)
  have right : ell<(b+1)*(2*s) := (Nat.div_lt_iff_lt_mul width).mp (Nat.lt_succ_self b)
  have two : 2≤b := (show 2≤requiredBlocks F by dsimp [requiredBlocks]; omega).trans lower
  have slack := Nat.mul_le_mul_right s (show 48≤24*b by omega)
  refine ⟨lower,left,?_⟩
  change n≤72*(b*s)
  nlinarith only [chain,right,slack]

end
end Erdos132
