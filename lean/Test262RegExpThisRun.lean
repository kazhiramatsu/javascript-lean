import Test262RegExpThisBinding

/-! A miss preserves the initializer. The expected expression is
evaluated in the surrounding Script, where top-level this always has
the identity of the global this binding. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpThis
open Objects
open Values (Text Datum)
open RegExpCallback (prepare Prepared prepared invoke Invoked invoked)
open RegExpClosures (write localVar)
open RegExpIterator (globalId)

inductive Expected where
  | top
  | primitive (value : Datum)
  deriving Lean.ToExpr

structure Program where
  name : String
  init : Datum
  source : RegExpSyntax.Literal
  subject : Text
  expected : Expected
  deriving Lean.ToExpr

def observe : Expected → Option Objects.Value → Bool
  | .top,some (.object i) => decide (i = globalId)
  | .primitive d,some (.primitive v) => Harness.same v d
  | _,_ => false

inductive Observed : Expected → Option Objects.Value → Prop where
  | global : Observed .top (some (.object globalId))
  | same : Harness.same v d = true → Observed (.primitive d) (some (.primitive v))

theorem observed (ok : observe e v = true) : Observed e v := by
  unfold observe at ok
  split at ok
  next =>
    cases of_decide_eq_true ok
    exact .global
  next => exact .same ok
  next => cases ok

def check (strict : Bool) (p : Program) :=
  match prepare (.inline p.source) with
  | some (c,h) =>
    match invoke c (capture strict p.name) (write h p.name (.primitive p.init)) p.subject with
    | some (.normal _,t) => observe p.expected (localVar t p.name)
    | _ => false
  | none => false

def Verified (strict : Bool) (p : Program) :=
  ∃ c h v t, Prepared (.inline p.source) c h ∧
    Invoked c (capture strict p.name) (write h p.name (.primitive p.init)) p.subject (.normal v,t) ∧
    Observed p.expected (localVar t p.name)

theorem verified (ok : check strict p = true) : Verified strict p := by
  unfold check at ok
  split at ok
  next c h pre =>
    split at ok
    next v t hit => exact ⟨c,h,v,t,prepared pre,invoked hit,observed ok⟩
    next => cases ok
  next => cases ok

end JsProof.Test262.RegExpThis
