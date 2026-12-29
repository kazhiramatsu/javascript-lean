import Test262BoundSurface
import Test262BoundInvocation

/-! The target body either completes normally or reads a restricted
property of the bound wrapper. A relay that just returns this call
propagates its abrupt completion unchanged. The public apply property
of the target plays no role in bound [[Call]]. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.BoundDispatch
open Objects
open BoundProperties (Restricted)
open BoundSurface (Store Extra Declaration)
open Values (Datum)

inductive Expected where
  | normal | typeError | testError
  deriving Repr, Lean.ToExpr

inductive Program where
  | discard (fn : String) (early : List Datum)
  | relay (fn name : String) (k : Restricted) (xs : List Datum) (want : Expected)
  | shadow (fn name : String) (early late : List Datum) (want : Expected)
  deriving Repr, Lean.ToExpr

def descriptor (fn name : String) (early : List Datum) : Declaration :=
  ⟨fn,[],.omitted,none,name,early.drop 1⟩

def receiver (early : List Datum) : Objects.Value :=
  .primitive (early.head?.getD .undef)

def binding (d : Declaration) (self : Objects.Value) : BoundForward.Binding :=
  {BoundSurface.bound d with receiver := self}

def create (d : Declaration) (self : Objects.Value) : Store :=
  let h := BoundSurface.attach d BoundSurface.start
  {h with extra := {h.extra with captured := some (binding d self)}}

def Created (d : Declaration) (self : Objects.Value) (h : Store) :=
  h.node BoundSurface.wrapper = some (BoundSurface.fieldsFree d) ∧
  h.extra.captured = some (binding d self) ∧
  BoundSurface.callable h BoundSurface.wrapper = true ∧
  BoundSurface.start.node BoundSurface.wrapper = none

theorem created (d : Declaration) (self : Objects.Value) : Created d self (create d self) :=
  ⟨rfl,rfl,rfl,rfl⟩

def targetCall (body : Option Restricted) : BoundForward.Call Extra :=
  fun h target _ _ => do
    guard (target == BoundSurface.target)
    match body with
    | none => return (.normal .undef,h)
    | some k =>
      Objects.get BoundSurface.invoke h BoundSurface.wrapper k.key (.object BoundSurface.wrapper) 6

def invoke (h : Store) (body : Option Restricted) (xs : List Datum) := do
  let b ← h.extra.captured
  b.invoke (targetCall body) h .undef (xs.map BoundInvocation.bindingValue)

theorem direct {h : Store} {b : BoundForward.Binding} (saved : h.extra.captured = some b)
    (correct : b.target = BoundSurface.target) (xs : List Datum) :
    invoke h none xs = some (.normal .undef,h) := by
  rw [invoke,saved]
  change targetCall none h b.target b.receiver (b.args ++ xs.map BoundInvocation.bindingValue) = _
  rw [correct]
  rfl

theorem restricted (d : Declaration) (self : Objects.Value) (k : Restricted)
    (xs : List Datum) :
    invoke (create d self) (some k) xs = some (.typeError,create d self) := by
  have path : BoundProperties.Chain (create d self) BoundSurface.wrapper BoundSurface.parent
      k.key BoundSurface.thrower := BoundProperties.initialized_chain
    (root := BoundSurface.root) (arity := d.parameters.length) (captured := d.fixed.length)
    (s := BoundProperties.ascii d.fn) rfl rfl k
  exact BoundProperties.read_throws (call := BoundSurface.invoke) path rfl 4

theorem cause (d : Declaration) (self : Objects.Value) (k : Restricted) :
    Objects.Get BoundSurface.invoke (create d self) BoundSurface.wrapper k.key
      (.object BoundSurface.wrapper) 6 (.typeError,create d self) :=
  Objects.get_iff.mpr (restricted d self k [])

end JsProof.Test262.BoundDispatch
