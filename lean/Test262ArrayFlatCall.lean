import Test262ArrayFlatCallback

/-!
Read each method before its arguments. The frame retains the dispatch
heap, actual receiver, mapper closure and depth. Failure to model any
getter or callback rejects the certificate.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayFlat
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text number Reader)
open IteratorCells (State Memory plain literal Elements)
open IteratorCells.Read (binding value array)
open IteratorCells.Id (root source control expected repeated arrayCtor arrayProto global)
open Assign (lengthKey indexKey)
open ArrayThis.Read (returned bool endLine)
open ArrayPrepare.Read (small raises endRaises)
open Iteration
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open ArrayThis (checkedField checked_get methodId variableSlot)
open ArrayPrepare (functionProto callId rangeProto freshError exception)
open ArrayEdge (pushId push)
open IteratorMutate (setValue assigned)
open Assignments (ascii)

open Compound.ArithmeticNumber (sum product)

structure Frame where
  request : Objects.ArrayFlat.Request
  body : Body
  heap : Memory

def Style.receiver (alias : Bool) (h : Memory) (base : ObjectId) (mapped : Bool) :
    Style → Option (V × Memory)
  | .direct => some (.object base,h)
  | .call x => do
    guard (checkedField h (fn mapped) (key "call") (.object callId))
    x.one alias h
  | .bound x => do
    guard (checkedField h (fn mapped) (key "bind") (.object bindFn))
    let (v,t) ← x.one alias h
    return (v,(t.allocate ArrayAt.fn).2)

def supported : V → Bool
  | .object _ | .primitive .null | .primitive .undef => true
  | _ => false

def Call.prepare (alias strict : Bool) (h : Memory) (c : Call) : Option Frame := do
  let (.object i,t) ← c.base.one alias h | none
  guard (checkedField t i (key (textOf c.mapped)) (.object (fn c.mapped)))
  let (receiver,t) ← c.style.receiver alias t i c.mapped
  guard (supported receiver)
  let (a,b,t) ← c.first.setup alias strict t
  let (self,t) ← c.thisArg.one alias t
  let m := if c.mapped then Objects.ArrayFlat.Method.flatMap a self else .flat a
  return ⟨⟨m,receiver⟩,b,t⟩

def width := 32
def layers := 12

def Call.run (alias strict : Bool) (h : Memory) (c : Call) : Option Reply := do
  let f ← c.prepare alias strict h
  let z ← Objects.ArrayFlat.invoke (engine f.body) width layers f.heap f.request
  guard (decide (z.2.extra.bad = false))
  return z

def Call.Ran (a s : Bool) (h : Memory) (c : Call) (z : Reply) :=
  ∃ f, c.prepare a s h = some f ∧
    Objects.ArrayFlat.Executes (engine f.body) width layers f.heap f.request z ∧
    z.2.extra.bad = false

variable {a s : Bool} {h t : Memory} {c : Call} {z : Reply} {v : V}

theorem dispatched {f} (ok : c.prepare a s h = some f) :
    ∃ i u, c.base.one a h = some (.object i,u) ∧
      Get IteratorCells.invoke u i (key (textOf c.mapped)) (.object i) u.nodes.length
        (.normal (.object (fn c.mapped)),u) := by
  obtain ⟨⟨x,u⟩,hit,eq⟩ := unpack ok
  cases x with
  | object i =>
    obtain ⟨_,seen,_⟩ := unpack eq
    exact ⟨i,u,hit,checked_get (guarded seen)⟩
  | _ => cases eq

theorem call_iff : c.run a s h = some z ↔ c.Ran a s h z := by
  constructor
  · intro ok
    obtain ⟨f,found,ok⟩ := unpack ok
    obtain ⟨x,done,ok⟩ := unpack ok
    obtain ⟨_,guardedHeap,ok⟩ := unpack ok
    cases ok
    exact ⟨f,found,Objects.ArrayFlat.invoke_iff.mp done,of_decide_eq_true (guarded guardedHeap)⟩
  · rintro ⟨f,found,done,ok⟩
    exact repack found (repack (Objects.ArrayFlat.invoke_iff.mpr done)
      (repack (GeneratorMeta.entrust (decide_eq_true ok)) rfl))

theorem Call.Ran.fixed {other : Reply} (first : c.Ran a s h z) (second : c.Ran a s h other) :
    z = other := Option.some.inj ((call_iff.mpr first).symm.trans (call_iff.mpr second))

def Expr.eval (alias strict : Bool) (h : Memory) : Expr → Option (V × Memory)
  | .literal x => x.one alias h
  | .read name k => do
    let .object i ← readVar h name | none
    return (← Indexed.read h i ((k.map indexKey).getD lengthKey),h)
  | .invoke c => do
    let (.normal v,t) ← c.run alias strict h | none
    return (v,t)

def Expr.Evaluated (a s : Bool) (h : Memory) (v : V) (t : Memory) : Expr → Prop
  | .literal x => x.one a h = some (v,t)
  | .read name k => ∃ i, readVar h name = some (.object i) ∧
    Get IteratorCells.invoke h i ((k.map indexKey).getD lengthKey) (.object i)
      h.nodes.length (.normal v,t)
  | .invoke c => c.Ran a s h (.normal v,t)

theorem evaluated {x : Expr} (ok : x.eval a s h = some (v,t)) :
    x.Evaluated a s h v t := by
  cases x with
  | literal => exact ok
  | read =>
    obtain ⟨o,bound,ok⟩ := unpack ok
    cases o with
    | object i =>
      obtain ⟨_,seen,eq⟩ := unpack ok
      cases eq
      exact ⟨i,bound,Indexed.get_data seen _⟩
    | _ => cases ok
  | invoke =>
    obtain ⟨⟨status,_⟩,done,ok⟩ := unpack ok
    cases status <;> cases ok
    exact call_iff.mp done
end JsProof.Test262.ArrayFlat
