import Test262OptionalLoopControl

/-!
Expected counts and strings come from the source and never steer
execution. Evaluation collects the values at each check. Only an
agreement at every check denotes a successful Script. A mismatch is
not a witness for evaluation beyond the failed assertion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.OptionalLoop
open GeneratorMeta (ascii)
open JsProof.Values (Text)

inductive Program where
  | single (skip : Bool) (expected : Nat)
  | repeatFor (expected : List Nat)
  | keyList (expected : Text)
  | fails
  deriving DecidableEq, Lean.ToExpr

inductive Observation where
  | one (out : Counters)
  | many (out : Batch)
  | names (keys : List Text) (result : Text)
  | caught (reasons : List ForOf.Fault)
  deriving DecidableEq

def evaluate : Program → Option Observation
  | .single skip _ => do
    let h ← once skip (initial {})
    pure (.one h.extra)
  | .repeatFor _ => sequence.map Observation.many
  | .keyList _ => do
    let (keys,_) ← listed
    pure (.names keys (keys.foldl List.append []))
  | .fails => fieldErrors.map Observation.caught

def accept : Program → Observation → Bool
  | .single _ n,.one s => decide (n = s.count)
  | .repeatFor expected,.many batch => decide (expected = batch.answers)
  | .keyList expected,.names _ result => decide (expected = result)
  | .fails,.caught reasons => decide (reasons = errors)
  | _,_ => false

def observed : Program → Observation
  | .single skip _ =>
    .one {count := 1,trace := if skip then [.increment] else [.access,.increment]}
  | .repeatFor _ => .many ⟨[1,0,0,1,0],{count := 1,trace := accesses}⟩
  | .keyList _ => .names [ascii "a",ascii "b"] (ascii "ab")
  | .fails => .caught errors

theorem execution (p : Program) : evaluate p = some (observed p) := by
  cases p with
  | single skip _ => cases skip <;> rfl
  | repeatFor | keyList | fails => rfl

def Agrees : Program → Prop
  | .single _ n => n = 1
  | .repeatFor expected => expected = [1,0,0,1,0]
  | .keyList expected => expected = ascii "ab"
  | .fails => True

def check (p : Program) := (evaluate p).any (accept p)

theorem answer (p : Program) : check p = true ↔ Agrees p := by
  rw [check,execution,Option.any_some]
  cases p with
  | single | repeatFor | keyList => exact decide_eq_true_eq.to_iff
  | fails => exact ⟨fun _ => True.intro,fun _ => rfl⟩

theorem check_iff (p : Program) :
    check p = true ↔ ∃ r, evaluate p = some r ∧ accept p r = true := by
  rw [check,execution,Option.any_some]
  constructor
  · intro yes; exact ⟨_,rfl,yes⟩
  · rintro ⟨_,eq,yes⟩; cases eq; exact yes

end JsProof.Test262.OptionalLoop
