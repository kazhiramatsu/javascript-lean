import Test262IteratorLimitsRealm

/-! A thrown RangeError comes from checking the Number, after
ToNumber and before capturing next. BigInt, Symbol and a failed
@@toPrimitive conversion fail earlier. A normal invocation must
return a suspended helper. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorLimits
open Objects Values
open GeneratorMeta (V key guarded)
open IteratorTrace (Memory Response)
open IteratorInputs (State demand)
open IteratorPlan (staticRead static_get)
open Iteration.Guard (count validate Validated)

inductive Argument where
  | literal (x : ArrayScripts.Constant)
  | bigZero
  | symbol (name : Option Text)
  | hook
  deriving Repr, Lean.ToExpr

def evaluate (site : Option Site) (s : State) : Argument → Option (V × State)
  | .literal x => some (.primitive x.value,s)
  | .bigZero => some (.primitive (.big 0),s)
  | .symbol name => do
    let (.normal v,t) ← demand s (.symbol name) | none
    return (v,t)
  | .hook => site.map fun x => (.object x.owner,s)

theorem negated_nan : Number.nan.negate = .nan := rfl

theorem rejected_number (site : Option Site) (h : Memory) (n : Number)
    (invalid : count .fixed n = none) :
    Validated (context site) .fixed h (.primitive (.number n)) .limit
      (.throwValue (raise h).1,(raise h).2) := by
  apply Iteration.Guard.validate_iff.mp
  change some (Iteration.Guard.decideCount (context site) .fixed (.normal n,h)) = _
  rw [Iteration.Guard.decideCount,invalid]
  rfl

theorem negative_fraction (site : Option Site) (h : Memory) (n : Number) {units : Nat}
    (negative : n.finiteUnits = some (true,units)) (small : units < 2^1074) :
    Validated (context site) .fixed h (.primitive (.number n)) .limit
      (.normal (some (.finite 0)),h) := by
  apply Iteration.Guard.validate_iff.mp
  change some (Iteration.Guard.decideCount (context site) .fixed (.normal n,h)) = _
  rw [Iteration.Guard.decideCount,Iteration.Guard.trunc_negative_fraction _ n negative small]

inductive Want where
  | typeError | rangeError | normal
  deriving Repr, Lean.ToExpr

structure Trial where
  arg : Argument
  want : Want
  deriving Repr, Lean.ToExpr

def expect (s : State) : Want → Response → Bool
  | .typeError,x => IteratorInputs.checkResult .typeError (IteratorInputs.lift s x)
  | .normal,x => IteratorInputs.checkResult .suspended (IteratorInputs.lift s x)
  | .rangeError,(.throwValue (.object id),t) =>
    decide (staticRead t id (key "constructor") = some (.object rangeId))
  | _,_ => false

def Expected (s : State) : Want → Response → Prop
  | .typeError,x => IteratorInputs.Observed .typeError (IteratorInputs.lift s x)
  | .normal,x => IteratorInputs.Observed .suspended (IteratorInputs.lift s x)
  | .rangeError,(.throwValue (.object id),t) =>
    ∀ op : Calls IteratorTrace.Cell, Get op t id (key "constructor") (.object id) t.nodes.length
      (.normal (.object rangeId),t)
  | _,_ => False

theorem expected {s want out} (ok : expect s want out = true) : Expected s want out := by
  cases want with
  | normal => exact IteratorInputs.observed ok
  | typeError => exact IteratorInputs.observed ok
  | rangeError =>
    obtain ⟨tag,t⟩ := out
    cases tag with
    | throwValue v =>
      cases v with
      | object id => exact static_get (of_decide_eq_true ok)
      | _ => cases ok
    | _ => cases ok

end JsProof.Test262.IteratorLimits
