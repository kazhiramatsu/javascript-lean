import Test262TypedSetGateGeometry

/-!
Only failures before the first read of a source element belong to
this profile. The phase and any prior calls on ordinary objects are
part of the receipt, as is the identity of a thrown Test262Error.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetGate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout targetId target bufferId)
open TypedArrayIndex (Sample Prepared)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedCtorBuffer.Read (thrower)
open TypedArrays.Transfer (Context End Ops Runs Status Info Phase)
open TypedArrays.Species (number)
open Assign (lengthKey indexKey)

def effects (i : ObjectId) (second : Bool) : List Event :=
  let final := Event.fail (.object i)
  if second then [.inherited (.object i),final] else [final]

def expectedSource (cfg : Setup) : Origin → Phase × List Event
  | .nullish _ => (.box,[])
  | .record id => match cfg with
    | .lengthGetter => (.getLength,effects Id.obj false)
    | .nested =>
      let second := decide (id = Id.second)
      (.length,effects (if second then Id.nested2 else Id.nested1) second)
    | _ => (.length,[])
  | _ => (.range,[])

def expected (cfg : Setup) (c : Call) : Phase × List Event :=
  match c.offset with
  | .symbol _ => (.offset,[])
  | .object i => (.offset,effects i (decide (i = Id.second)))
  | .primitive (.number x) => match ArraySearch.truncate x with
    | .negative _ | .negInfinity => (.negative,[])
    | _ => expectedSource cfg c.source
  | _ => expectedSource cfg c.source

abbrev StatusOK (cfg : Setup) (c : Call) (z : End State) :=
  z.heap.extra.bad = false ∧ (z.phase,z.heap.extra.effects) = expected cfg c

def accepts (z : End State) : Claim → Bool
  | .typeError => decide (z.status = .typeError ∧ z.heap.extra.error = none)
  | .rangeError => decide (z.status = .rangeError ∧ z.heap.extra.error = none)
  | .test =>
    match z.heap.extra.error with
    | none => false
    | some id =>
      decide (z.status = .thrown (.object id) ∧ z.heap.node id = some errorObject)

inductive Observed (z : End State) : Claim → Prop
  | typeError : z.status = .typeError → z.heap.extra.error = none → Observed z .typeError
  | rangeError : z.status = .rangeError → z.heap.extra.error = none → Observed z .rangeError
  | test : z.heap.extra.error = some i → z.status = .thrown (.object i) →
      z.heap.node i = some errorObject → Observed z .test

theorem observed {z : End State} {claim : Claim} (ok : accepts z claim = true) :
    Observed z claim := by
  cases claim with
  | typeError =>
    obtain ⟨err,clear⟩ := of_decide_eq_true ok
    exact .typeError err clear
  | rangeError =>
    obtain ⟨err,clear⟩ := of_decide_eq_true ok
    exact .rangeError err clear
  | test =>
    rw [accepts] at ok
    cases hit : z.heap.extra.error with
    | none => rw [hit] at ok;cases ok
    | some i =>
      rw [hit] at ok
      obtain ⟨status,named⟩ := of_decide_eq_true ok
      exact .test hit status named

def evaluate (family : Family) (cfg : Setup) (c : Call) :=
  TypedArrays.Transfer.run c.context (ops family c) 20 (initial cfg c.source) .start

def test (family : Family) (cfg : Setup) (c : Call) :=
  validates family c &&
  match evaluate family cfg c with
  | none => false
  | some z => decide (StatusOK cfg c z) && accepts z c.expect

structure Completed (family : Family) (cfg : Setup) (e : Element) (f : Factory) (c : Call) : Prop where
  geometry : Represents family c e f
  effect : ∃ z, Runs c.context (ops family c) (initial cfg c.source) .start z ∧
    StatusOK cfg c z ∧ Observed z c.expect

theorem completed {p : Program} {e : Element} {f : Factory} {half : Bool}
    {flags : Features} {c : Call} (single : p.family ≠ .all)
    (observedTest : test p.family p.setup c = true)
    (seen : e ∈ p.family.elements half) (selected : f ∈ factories .mutable flags) :
    Completed p.family p.setup e f c := by
  rw [test,Bool.and_eq_true] at observedTest
  obtain ⟨image,ok⟩ := observedTest
  refine ⟨represented single image seen selected,?_⟩
  cases ran : evaluate p.family p.setup c with
  | none => rw [ran] at ok;cases ok
  | some z =>
    rw [ran] at ok
    obtain ⟨effect,checked⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨z,TypedArrays.Transfer.sound (ctx:=c.context) (ops:=ops p.family c)
      (h:=initial p.setup c.source) (p:=.start) (n:=20) ran,of_decide_eq_true effect,
      observed checked⟩
end JsProof.Test262.TypedSetGate
