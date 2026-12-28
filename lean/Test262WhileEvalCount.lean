import Test262WhileEvalMachine
import Test262Assert

/-!
The eval client checks the actual value from the completed loop against a second independent literal. The inverse implication uses determinism, so the relational certificate does not depend on the executable fold.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.WhileEval
open WhileLoop (Order Execution)
open ForOf (Scalar Exit)
open ClassicFor (Final)
open ClassicForUpdate (Exact fits)

def equal (x y : Scalar) := Harness.strict x.datum y.datum

structure Count where
  mode : Mode
  order : Order
  i : Nat
  j : Nat
  limit : Nat
  expected : Scalar
  expectedValue : Scalar
  deriving Lean.ToExpr

def Count.steps (p : Count) := p.limit - p.i

def allowed (p : Count) : Bool :=
  decide (p.i < p.limit) && fits p.limit && fits (p.j+p.steps)

structure Safe (p : Count) : Prop where
  positive : p.i < p.limit
  left : p.limit ≤ 2^53
  right : p.j+p.steps ≤ 2^53

theorem allowed_iff : allowed p = true ↔ Safe p := by
  rw [allowed,fits,fits,Bool.and_eq_true,Bool.and_eq_true,
    decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq]
  exact ⟨fun h => ⟨h.1.1,h.1.2,h.2⟩,fun h => ⟨⟨h.positive,h.left⟩,h.right⟩⟩

def Count.field (p : Count) (s : State) :=
  match p.mode with
  | .direct => s.i
  | .split => s.j

def matchCount (p : Count) (r : Final State) : Bool :=
  match r.exit with
  | .normal (some v) => equal (.num (p.field r.state)) p.expected && equal v p.expectedValue
  | _ => false

def MatchedCount (p : Count) (r : Final State) : Prop :=
  ∃ v, r.exit = .normal (some v) ∧ equal (.num (p.field r.state)) p.expected = true ∧
    equal v p.expectedValue = true

theorem matchCount_iff : matchCount p r = true ↔ MatchedCount p r := by
  constructor
  · intro h
    unfold matchCount at h
    cases eq : r.exit with
    | normal v =>
      rw [eq] at h
      cases v with
      | none => cases h
      | some v => exact ⟨v,eq,by rw [Bool.and_eq_true] at h; exact h⟩
    | _ => rw [eq] at h; cases h
  · rintro ⟨_,eq,x,y⟩
    rw [matchCount,eq]
    change (equal _ _ && equal _ _) = true
    rw [x,y];rfl

def checkCount (p : Count) :=
  allowed p && match plan p.mode p.steps p.i with
    | some es => matchCount p (result es p.i p.j .undef)
    | none => false

structure Counted (p : Count) : Prop where
  safe : Safe p
  incrementsI : ∀ x, p.i ≤ x → x < p.limit → Exact x ∧ Exact (x+1)
  incrementsJ : ∀ y, p.j ≤ y → y < p.j+p.steps → Exact y ∧ Exact (y+1)
  trace : ∃ es r, Plan p.mode p.steps p.i es ∧
    (∀ f, Execution p.order (code p.limit f) [] (tests p.order p.steps) ⟨p.i,p.j,es⟩ r) ∧
    r.state.i = p.limit ∧ p.j ≤ r.state.j ∧ r.state.j ≤ p.j+p.steps ∧
    r.state.moves = [] ∧ MatchedCount p r

theorem count_iff : checkCount p = true ↔ Counted p := by
  rw [checkCount,Bool.and_eq_true,allowed_iff]
  constructor
  · rintro ⟨ok,h⟩
    have count : p.i + p.steps = p.limit := Nat.add_sub_of_le (Nat.le_of_lt ok.positive)
    have first := increments (i := p.i) (n := p.steps) (by rw [count];exact ok.left)
    rw [count] at first
    refine ⟨ok,first,increments ok.right,?_⟩
    cases known : plan p.mode p.steps p.i with
    | none => rw [known] at h;cases h
    | some es =>
      rw [known] at h
      have moves := plan_iff.mp known
      have ⟨eq,lo,hi,nil,_⟩ := final_state es p.i p.j .undef
      rw [moves.length,count] at eq
      rw [moves.length] at hi
      exact ⟨es,_,moves,execution _ moves count ok.positive _,eq,lo,hi,nil,matchCount_iff.mp h⟩
  · rintro ⟨ok,_,_,es,r,moves,runs,_,_,_,_,okResult⟩
    have count : p.i + p.steps = p.limit := Nat.add_sub_of_le (Nat.le_of_lt ok.positive)
    let f : Fallback := fun i j => (.normal none,⟨i,j,[]⟩)
    have unique := (runs f).deterministic (execution _ moves count ok.positive _ _)
    rw [unique.2] at okResult
    refine ⟨ok,?_⟩
    rw [plan_iff.mpr moves]
    exact matchCount_iff.mpr okResult

end JsProof.Test262.WhileEval
