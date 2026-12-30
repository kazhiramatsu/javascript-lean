import Test262RegExpExecFallbackStep

/-! The assertion body is evaluated separately from the preceding
normal completion. A failure in the first call cannot discharge the
second assertion. Error constructors are resolved before the thunk. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.RegExpExecFallback
open Objects
open Values (Text Datum)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpTemplate (text Frame Created create created library)
open RegExpCallableResult (initial iteratorPath matchPath)
open RegExpExec (execKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open Iteration
open RegExpMatchReject (put written)
open PrimitiveHome (key)
open RegExpIterator (functionPrototype globalId)

inductive Expected where
  | typeError | rangeError
  deriving Lean.ToExpr

def otherId := initial.nodes.length

def start : World :=
  let g := (initial.node globalId).getD {}
  let h := initial.setNode globalId (g.put (key "RangeError") (BoxedBrand.link otherId))
  (h.allocate (proto functionPrototype)).2

def Expected.id : Expected → ObjectId
  | .typeError => RegExpStrictReset.errorId
  | .rangeError => otherId

def Expected.path : Expected → Lookup
  | .typeError => RegExpStrictReset.kind
  | .rangeError => ⟨globalId,key "RangeError",.object otherId⟩

theorem distinct : Expected.rangeError.id ≠ Expected.typeError.id := by decide

structure Program where
  values : List Atom
  letter : Nat
  subject : Text
  second : Text
  expected : Expected
  deriving Lean.ToExpr

def step (p : Program) (v : Objects.Value) (h : World) : Option World := do
  let (x,t) ← create true [p.letter] [] h
  let u ← put t x.id execKey v
  let w ← fallback x p.subject v u
  if p.expected.path.check w then
    let z ← denied p.second v w
    if p.expected.id = Expected.typeError.id then some z else none
  else none

def Stepped (p : Program) (v : Objects.Value) (h z : World) : Prop :=
  ∃ x t u w, Created true [p.letter] [] h x t ∧
    Objects.Set StringScripts.getter t x.id execKey v (.object x.id) 3 (.normal true,u) ∧
    Fallback x p.subject v u w ∧ p.expected.path.Read w ∧ Denied p.second v w z ∧
    p.expected.id = Expected.typeError.id

theorem stepped (ok : step p v h = some z) : Stepped p v h z := by
  obtain ⟨⟨x,t⟩,made,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨u,stored,more⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨w,first,done⟩ := Assign.bind_some_iff.mp more
  split at done
  next checked =>
    obtain ⟨r,second,end'⟩ := Assign.bind_some_iff.mp done
    split at end'
    next same =>
      cases end'
      exact ⟨x,t,u,w,created made,written stored,used first,Lookup.read checked,failed second,same⟩
    next => cases end'
  next => cases done

def check (p : Program) := (loop p.values (step p) start).isSome
def Verified (p : Program) := ∃ t, Looped p.values (Stepped p) start t

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases hit : loop p.values (step p) start with
  | none => rw [hit] at ok; cases ok
  | some t => exact ⟨t,looped (fun h => stepped h) hit⟩

end JsProof.Test262.RegExpExecFallback
