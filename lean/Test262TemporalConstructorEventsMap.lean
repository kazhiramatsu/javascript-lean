import Test262TemporalConstructorEventsConvert
import ObjectArrayDenseForEach
import ObjectArrayFromWrites
import ObjectIteratorIndexedDrain

/-!
Map the dense argument array in an ordinary realm with the default
Array species. Each call allocates a separate observer and keeps
its captured argument and index in allocation order.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalConstructorEvents
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalLex (Reader take word string endTest)
open TemporalInvalid (Realm Site Live Ready New MemberLookup Enters)
open TemporalBagEvents (Bag Scalar Events Hint Steps Reads events verify results checkLog log_eq)
open TemporalStringPrecision (Bound bound)
open TemporalTypes (Part TypeErrorInfo Global Caught)
open Rounding (Civil)
open TemporalBagEvents.Read (binding empty array compare)
open TemporalTypes (Available Walk)
open TemporalBagEvents (State getLabel callLabel)
open TemporalDifferenceEvents (dummy)
open Objects.Iteration

abbrev Captures := List (ObjectId × V × V)

def callbackNode := GeneratorMeta.fn 0 "" 2

def source (xs : List Nat) : Heap Captures :=
  ⟨[{}, Arrays.build (some 0) 0 [], callbackNode,
    Arrays.build (some 1) xs.length ((numbers xs).map some),
    {},{},{},{},{}], []⟩

def wrap (h : Heap Captures) : ArrayCallback.Invocation → Option (Outcome Captures V)
  | ⟨.object 2,.primitive .undef,[v,j,.object 3]⟩ =>
    let (i,t) := h.allocate TemporalObserved.wrap
    some (.normal (.object i),{t with extra := (i,v,j)::h.extra})
  | _ => none

def ops : ArrayCallback.Ops Captures where
  base := ArrayCallback.Dense.base (fun _ _ _ h => (.typeError,h))
  callable h v := decide (v = .object 2 ∧ h.node 2 = some callbackNode)
  invoke := wrap
  allocate h _ n := ArrayFrom.arrayTarget 1 h (some n)
  create := ArrayFrom.arrayDefine

def request : ArrayCallback.Request := ⟨.map,.object 3,.object 2,none⟩

def captured : Nat → List Nat → Captures
  | _,[] => []
  | i,n::xs => (10+i,(literal n).value,ArrayFrom.index i) :: captured (i+1) xs

def mapped (xs : List Nat) : Option (Heap Captures) := do
  let (.normal (.object 9),t) ← ArrayCallback.invoke ops (source xs) request 10 | none
  guard (decide (t.extra.reverse = captured 0 xs))
  return t

def Mapped (xs : List Nat) (t : Heap Captures) :=
  (∃ trail, ArrayCallback.Executes ops (source xs) request trail ∧
    trail.result = .normal (.object 9) ∧ trail.heap = t) ∧ t.extra.reverse = captured 0 xs

theorem mapped_ok {xs t} (ok : mapped xs = some t) : Mapped xs t := by
  obtain ⟨⟨v,h⟩,step,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨trail,steps,_,out⟩ := ArrayCallback.invoke_iff.mp step
  split at rest
  next u eq =>
    cases eq
    obtain ⟨_,yes,same⟩ := Assign.bind_some_iff.mp rest
    cases same
    exact ⟨⟨trail,steps,congrArg Prod.fst out,congrArg Prod.snd out⟩,
      of_decide_eq_true (Resolution.guard_true yes)⟩
  next => cases rest

end JsProof.Test262.TemporalConstructorEvents
