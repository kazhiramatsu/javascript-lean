import Test262TryFinallyCall
import Test262ThrowAliasReference
import Test262ParameterScopeClosure
import Test262Assert

/-!
An ordinary nested function throws its object argument and returns from the handler. The observed expression is either x resolved from the lexical chain, or e.x read from the same thrown object with the receiver preserved. Each invocation allocates a fresh world.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TryBindings
open JsProof.Values (Datum)
open ParameterScope (Store Closure variables)
open GeneratorMeta (ascii unpack repack)

inductive Origin where
  | binding | property
  deriving Lean.ToExpr

structure Program where
  outer : Option Datum
  parameter : Option Datum
  inner : Option Datum
  field : Option Datum
  origin : Origin
  expected : Datum
  deriving Lean.ToExpr

abbrev World := Objects.Heap Store

def key := Objects.Key.string (ascii "x")
def literal (v : Option Datum) : Objects.Object :=
  {prototype := some 0,properties :=
    match v with
    | none => []
    | some a => [(key,.fresh (.primitive a))]}

def setup (p : Program) : Store :=
  let s : Store := {}
  let s := match p.outer with
    | none => s
    | some x => s.put .global "x" (some (.value x))
  let s := match p.parameter with
    | none => s
    | some x => s.put .parameter "x" (some (.value x))
  match p.inner with
  | none => s
  | some x => s.put .parameter "x" (some (.value x))

def Program.heap (p : Program) : World := ⟨[{},literal p.field],setup p⟩
def noGetter : Objects.Calls Store := fun _ _ _ s => (.typeError,s)
def useX : Closure := ⟨variables,"x"⟩

/-- The handler's object identifier is the binding for e. The lexical
    chain used for x has a fresh leading frame with no x. -/
def access (origin : Origin) (i : Objects.ObjectId) (h : World) : Option (Datum × World) := do
  match origin with
  | .binding =>
    let v ← useX.invoke h.extra
    pure (v,h)
  | .property =>
    let (.normal (.primitive v),t) ← Objects.get noGetter h i key (.object i) 2 | none
    pure (v,t)

def handler (origin : Origin) : TryFlow.Handler World Objects.Value
  | .object i,h => do
    let (v,t) ← access origin i h
    pure (.returned (.primitive v),t)
  | _,_ => none

def innerCall (origin : Origin) (i : Objects.ObjectId) (h : World) :=
  TryFlow.call .undef .undef (TryFlow.raise (.object i)) (some (handler origin)) none h

def Called (origin : Origin) (i : Objects.ObjectId) (h : World) (v : Datum) (t : World) :=
  TryFlow.Called .undef .undef (TryFlow.raise (.object i)) (some (handler origin)) none
    h (.ok (.primitive v)) t

theorem called_iff {origin i h v t} :
    Called origin i h v t ↔ access origin i h = some (v,t) := by
  constructor
  · rintro ⟨r,ran,out⟩
    obtain ⟨u,hit,eq⟩ := (TryFlow.caught_iff (x := Objects.Value.object i) (t := h) rfl).mp ran
    rw [handler] at hit
    obtain ⟨⟨w,z⟩,read,eq'⟩ := unpack hit
    cases eq'
    change (TryFlow.Result.returned (Objects.Value.primitive w),z) = (r,t) at eq
    cases eq
    cases out
    exact read
  · intro ok
    refine ⟨.returned (.primitive v),?_,.returned⟩
    exact (TryFlow.caught_iff (x := Objects.Value.object i) (t := h) rfl).mpr
      ⟨(.returned (.primitive v),t),by rw [handler];exact repack ok rfl,rfl⟩

theorem returned_iff {origin i h v t} :
    innerCall origin i h = some (.ok (.primitive v),t) ↔ Called origin i h v t :=
  TryFlow.call_iff

end JsProof.Test262.TryBindings
