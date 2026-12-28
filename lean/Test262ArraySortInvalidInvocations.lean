import Test262ArraySortInvalidMessages

/-!
Resolve both inherited calls and the two borrowed forms. Before the
exception each getter-free method lookup and each selected argument
leaves the same heap. Comparator rejection has zero indexed steps even
when the hypothetical next operation would have observable effects.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySortInvalid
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
open ArrayEdge.Read (throwing)
open ArraySort (Method Executes)

def Reads (h : Memory) (i : ObjectId) (k : Key) (v : V) :=
  Get IteratorCells.invoke h i k (.object i) h.nodes.length (.normal v,h)

def Program.Links (p : Program) : Prop :=
  Reads p.initial source (key p.body.name) (.object methodId) ∧
  Reads p.initial freshId (key p.body.name) (.object methodId) ∧
  Reads p.initial arrayCtor (key "prototype") (.object arrayProto) ∧
  Reads p.initial arrayProto (key p.body.name) (.object methodId) ∧
  Reads p.initial methodId (key "call") (.object callId)

theorem links (p : Program) : p.Links := by
  obtain ⟨n,s,b⟩ := p
  cases b <;> exact ⟨checked_get rfl,checked_get rfl,checked_get rfl,checked_get rfl,checked_get rfl⟩

def receiver (borrowed : Bool) : V := if borrowed then .object control else .object source

def Program.Failed (p : Program) (borrowed : Bool) (a : Arg) :=
  ArraySort.Gate.Rejected ops p.initial a.value ∧
    ArraySort.prepare ops p.initial ⟨p.body.method,receiver borrowed,a.value⟩ =
      some (.typeError,p.initial) ∧
    Executes ops p.initial ⟨p.body.method,receiver borrowed,a.value⟩ (.typeError,p.initial) 0

theorem failure {a : Arg} (bad : a.invalid = true) (p : Program) (borrowed : Bool) :
    p.Failed borrowed a := by
  have reject := rejects bad p.initial
  have err := ArraySort.Gate.before_receiver reject p.body.method (receiver borrowed)
  exact ⟨reject,err.1,err.2.1⟩

inductive Trials (p : Program) : List Trial → Prop
  | endOf : Trials p []
  | more : p.Failed a.borrowed a.arg → Trials p tail → Trials p (a::tail)

def fixed (xs : List Trial) := xs.all fun q => q.arg.invalid

theorem checked_fixed (p : Program) {xs : List Trial} (ok : fixed xs = true) : Trials p xs := by
  induction xs with
  | nil => exact .endOf
  | cons a tail ih =>
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
    exact .more (failure first p _) (ih rest)

def test (i length : Nat) := (Number.ofNat i).lt (.ofNat length)
def successor (i : Nat) :=
  decide (Compound.ArithmeticNumber.sum (.ofNat i) (.ofNat 1) = some (.ofNat (i+1)))

inductive Loop (p : Program) (render direct indirect : Text) (length : Nat) :
    Nat → List Arg → Prop
  | stop : Reads p.initial vectorId lengthKey (num length) → test i length = false →
      Loop p render direct indirect length i []
  | step : Reads p.initial vectorId lengthKey (num length) → test i length = true →
      Reads p.initial vectorId (indexKey i) a.value →
      Described render a s →
      Trials p [⟨false,a,s ++ direct⟩,⟨true,a,s ++ indirect⟩] →
      Compound.ArithmeticNumber.sum (.ofNat i) (.ofNat 1) = some (.ofNat (i+1)) →
      Loop p render direct indirect length (i+1) tail →
      Loop p render direct indirect length i (a::tail)

def loop (h : Memory) (length : Nat) : Nat → List Arg → Bool
  | i, [] => !test i length
  | i, a::rest =>
      test i length && checkedField h vectorId (indexKey i) a.value &&
      a.fragment.isSome && a.invalid && successor i && loop h length (i+1) rest
end JsProof.Test262.ArraySortInvalid
