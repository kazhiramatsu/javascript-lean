import Test262IteratorClosureRealm

/-! Exception and close effects use the actual receiver and heap.
The close method returns undefined, not an object. During completion
of a prior throw, the prior error still wins after the field write. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorClosure
open Objects
open GeneratorMeta (V)
open IteratorTrace (Memory Cell Response data allocate stuck raise)
open IteratorInputs (callback userNext)
open Keyed.Constructor (doneKey valueKey)
open Assignment.Closing (Hooks)
open Iteration (Moved Record)
open Iteration.Eager (Reaches Cursor failure)

inductive Next where
  | throws
  | step (value : Bool)
  deriving Repr, Lean.ToExpr

inductive FunctionArg where
  | missing | dormant | throws
  deriving Repr, Lean.ToExpr

def FunctionArg.value : FunctionArg → V
  | .missing => .undef
  | _ => .object callback

def advance (h : Memory) (i : ObjectId) : Next → Response
  | .throws => raise h "Error"
  | .step withValue =>
    match readClosed h i with
    | none => stuck h
    | some b =>
      let tail := if withValue then [(valueKey,Descriptor.fresh .undef)] else []
      allocate h {prototype := some IteratorTrace.root,properties := (doneKey,.fresh (on b)) :: tail}

def write (h : Memory) (i : ObjectId) (b : Bool) :=
  Objects.set IteratorTrace.call h i closedKey (on b) (.object i) h.nodes.length

def finish (h : Memory) (i : ObjectId) : Option Field → Response
  | none => stuck h
  | some f =>
    match write h i f.write with
    | some (.normal true,t) => (.normal .undef,t)
    | _ => stuck h

theorem closed {h i f t} (ok : finish h i (some f) = (.normal .undef,t)) :
    Objects.Set IteratorTrace.call h i closedKey (on f.write) (.object i) h.nodes.length
      (.normal true,t) := by
  rw [finish] at ok
  split at ok
  next put => cases ok; exact set_iff.mpr put
  · cases ok

def throwing (h : Memory) : FunctionArg → Response
  | .throws => raise h "Error"
  | _ => stuck h

def invoke (i : ObjectId) (step : Next) (fn : FunctionArg) (f : Option Field) : Calls Cell :=
  fun id self args h =>
    if id == callback && self == .undef then throwing h fn
    else if self == .object i && args.isEmpty then
      if id == userNext then advance h i step
      else if id == userReturn then finish h i f
      else stuck h
    else stuck h

def hooks (i : ObjectId) (step : Next) (fn : FunctionArg) (f : Option Field) : Hooks Cell :=
  ⟨invoke i step fn f,fun _ id => id == callback || id == userNext || id == userReturn⟩

def context (i : ObjectId) (step : Next) (fn : FunctionArg) (f : Option Field) :=
  {IteratorInputs.context with hooks := hooks i step fn f}

theorem step_failure {ops : Hooks Cell} {r h t stage cause} (c : Cursor)
    (got : Moved ops true r h (.failed stage cause,t)) :
    Reaches ops r h c 1 (failure cause,t) := .done (.failed got)

theorem callback_preserves {ops : Hooks Cell} {r : Record} {h t u fn args e returned}
    (c : Cursor) (v : V)
    (bad : ops.call fn .undef args h = (.throwValue e,t))
    (method : Get ops.call t r.iterator Assignment.Closing.returnKey
      (.object r.iterator) t.nodes.length returned)
    (effect : (Assignment.Closing.invoke ops r.iterator returned).2 = u) :
    Iteration.Eager.callback ops r c v h fn args = some (.stop (.throwValue e),u) := by
  rw [Iteration.Eager.callback_failure bad method v,effect]

end JsProof.Test262.IteratorClosure
