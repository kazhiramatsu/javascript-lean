import Test262IteratorForeignWrapperCalls
import ObjectBoundForward

/-! Function.prototype.call uses its first argument as a receiver.
With bind, the wrapper is allocated and its observable metadata is
read before the target is called. Both paths operate on the slot of
the receiver, independently of where the method was found. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorForeignWrapper
open Objects Values
open GeneratorMeta (V key guarded)
open IteratorTrace (Memory Cell Response root data allocate)
open IteratorForeign (Read access via callId bindId read)
open IteratorFrom (fn property)
open Iteration.From (Applied)
open Iteration.Helper (Request)

def perform (p : Pair) (done : Bool) (q : Request) (h : Memory) (_args : List V) :
    Option Response := do
  let out ← Iteration.From.apply (hooks done) root h p.foreign.slot q
  guard (!(data out.2).invalid)
  return out

theorem performed {p done q h args out} (ok : perform p done q h args = some out) :
    Applied (hooks done) root h p.foreign.slot q out ∧ (data out.2).invalid = false := by
  obtain ⟨a,ran,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,valid,eq⟩ := Assign.bind_some_iff.mp rest
  cases eq
  exact ⟨Iteration.From.apply_iff.mp ran,IteratorTrace.false_of_guard valid⟩

def next (p : Pair) (done : Bool) (h : Memory) (args : List V) : Option Response := do
  guard (access h p.localWrap.id (property .next) (.object (fn .next)))
  guard (via h .main (fn .next))
  perform p done .next h args

theorem ignores (p : Pair) (done : Bool) (h : Memory) (args : List V) :
    next p done h args = next p done h [] := rfl

def Next (p : Pair) (done : Bool) (h : Memory) (out : Response) :=
  Read h p.localWrap.id (property .next) (.object (fn .next)) ∧
  Read h (fn .next) (key "call") (.object (callId .main)) ∧
  Applied (hooks done) root h p.foreign.slot .next out ∧ (data out.2).invalid = false

theorem next_ok {p done h args out} (ok : next p done h args = some out) :
    Next p done h out := by
  obtain ⟨_,target,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,method,ran⟩ := Assign.bind_some_iff.mp rest
  exact ⟨read (guarded target),read (guarded method),performed ran⟩

theorem captured {p done h out} (ok : Next p done h out)
    (slot : p.foreign.slot = some record) :
    out = allocate h (answer done (ArrayCallback.indexValue 0)) := by
  have called := ok.2.2.1
  rw [slot] at called
  cases called
  exact arity_eq done h []

def binding (p : Pair) : BoundForward.Binding := ⟨fn .leave,.object p.foreign.id,[]⟩

def forward (p : Pair) (done : Bool) : BoundForward.Call Cell := fun h method self args => do
  guard (decide (method = fn .leave ∧ self = .object p.foreign.id))
  perform p done .leave h args

def leave (p : Pair) (done : Bool) (h : Memory) : Option Response := do
  guard (access h p.localWrap.id (property .leave) (.object (fn .leave)))
  guard (access h (fn .leave) (key "bind") (.object (bindId .main)))
  let (.normal _,t) ← BoundMetadata.bind (call done) (fn .leave) 0 h | none
  (binding p).invoke (forward p done) t (.primitive .undef) []

def Leave (p : Pair) (done : Bool) (h : Memory) (out : Response) :=
  Read h p.localWrap.id (property .leave) (.object (fn .leave)) ∧
  Read h (fn .leave) (key "bind") (.object (bindId .main)) ∧
  ∃ i t, BoundMetadata.Bound (call done) (fn .leave) 0 h (.normal i,t) ∧
    i = h.nodes.length ∧ (binding p).invoke (forward p done) t (.primitive .undef) [] = some out ∧
    Applied (hooks done) root t p.foreign.slot .leave out ∧ (data out.2).invalid = false

theorem leave_ok {p done h out} (ok : leave p done h = some out) :
    Leave p done h out := by
  obtain ⟨_,target,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,method,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨x,t⟩,bound,ran⟩ := Assign.bind_some_iff.mp rest
  cases x with
  | normal i =>
    have b := BoundMetadata.bind_iff.mp bound
    have request := (BoundForward.forwarded (b := binding p)
      (call := forward p done) (self := .primitive .undef) (h := t) (args := [])).mp ran
    obtain ⟨_,_,called⟩ := Assign.bind_some_iff.mp request
    exact ⟨read (guarded target),read (guarded method),i,t,b,
      (BoundMetadata.normal b).1,ran,performed called⟩
  | _ => cases ran

theorem live_return {p done h out} (ok : Leave p done h out)
    (slot : p.foreign.slot = some record) :
    ∃ t got, Get (call done) t iterator Assignment.Closing.returnKey (.object iterator)
      t.nodes.length got ∧ out = Iteration.From.afterReturn (hooks done) root iterator got := by
  obtain ⟨_,_,_,t,_,_,_,called,_⟩ := ok
  rw [slot] at called
  cases called with
  | leave got => exact ⟨t,_,got,rfl⟩

end JsProof.Test262.IteratorForeignWrapper
