import ObjectTemporalMonthOverflowFailure
import Test262TemporalShiftErrorStorage
import Test262TemporalDefaultDuration

/-!
Resolve both receiver names, the shared duration and the optional call to negated. Subtraction applies a second sign change after evaluating the argument.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthOverflow
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.MonthOverflow (Fails fails failed)
open TemporalTypes (negateDuration CreatedDuration createDuration)
open TemporalInvalid (Realm Site Ready New)
open TemporalShiftError (Env Context Held Defined make site admitted)
open TemporalStringPrecision (Bound bound)
open GeneratorMeta (key ascii V)
variable {S : Type} {r : Realm} {w u t z m : World S} {e : Env}
  {f : Family} {i j k h fn : ObjectId} {strict sub : Bool}
  {x y : Input} {v : Payload} {d : Duration}

structure Program where
  name : String
  first : Input
  amount : String
  fields : List Literal
  subtract : Bool
  second : Option (String × Input)
  deriving Lean.ToExpr

def Program.input (p : Program) : Input := ⟨.duration,p.fields⟩

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalShiftError.lexAll
open TemporalLex (take word arrow)
open TemporalConstruct (construct)

def date (ts : Tokens) : Option (String × Input × Tokens) := do
  let (id,t) ← word (← take [.word "const"] ts)
  guard (["maxYear","minYear","minYearMonth"].contains id)
  let (value,t) ← construct (← take [.eq] t)
  return (id,value,← take [.semi] t)

def assertion (id amount : String) (reverse : Bool) (ts : Tokens) :
    Option (Bool × Tokens) := do
  let t ← arrow (← take [.word "assert",.dot,.word "throws",.lp,.word "RangeError",
    .comma,.lp,.rp] ts)
  let (method,t) ← word (← take [.word id,.dot] t)
  guard (method = "add" ∨ method = "subtract")
  let t ← take [.lp,.word amount] t
  let t ← if reverse then take [.dot,.word "negated",.lp,.rp] t else some t
  return (decide (method = "subtract"),← take [.rp,.rp,.semi] t)

def parse (ts : Tokens) : Option Program := do
  let (name,x,t) ← date ts
  let (amount,t) ← word (← take [.word "const"] t)
  guard (amount = "duration" ∨ amount = "blank")
  let (input,t) ← construct (← take [.eq] t)
  guard (input.family = .duration)
  let (sub,t) ← assertion name amount false (← take [.semi] t)
  if t.isEmpty then return ⟨name,x,amount,input.args,sub,none⟩
  let (other,y,t) ← date t
  guard (name ≠ other ∧ x.family = y.family)
  let (again,[]) ← assertion other amount true t | none
  guard (sub = again)
  return ⟨name,x,amount,input.args,sub,some (other,y)⟩

def signed (sub : Bool) (d : Duration) := if sub then negateDuration d else d

def trial (sub : Bool) (x : Input) (d : Duration) : Bool :=
  (signed sub d).valid && x.evaluate.any (fails (signed sub d))

def check (p : Program) :=
  admitted p.first.family && (site p.first.family p.subtract).target.admitted &&
    match p.input.evaluate with
    | some (.duration d) => trial p.subtract p.first d &&
        p.second.all fun (_,y) => decide (p.first.family = y.family) &&
          (negateDuration d).valid && trial p.subtract y (negateDuration d)
    | _ => false

structure Trial (sub : Bool) (x : Input) (d : Duration) : Prop where
  valid : (signed sub d).valid = true
  failure : ∃ v, x.evaluate = some v ∧ Fails (signed sub d) v

theorem tested (ok : trial sub x d = true) : Trial sub x d := by
  obtain ⟨valid,bad⟩ := Bool.and_eq_true_iff.mp ok
  cases read : x.evaluate with
  | none => rw [read] at bad; cases bad
  | some v =>
    rw [read] at bad
    exact ⟨valid,v,read,failed bad⟩

end JsProof.Test262.TemporalMonthOverflow
