import ObjectTypedRapid
import Test262TypedCallback
import Test262TypedCtorNewObserve
import Test262TypedSpan

/-!
Pure callback results, lexical counters and strict value comparisons.
Fresh object and symbol results never escape ToBoolean. Captured values
in reductions instead preserve identity for every call.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedAnswer
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts FamilyZero)
open TypedCallback.Read (binding same raises finish method family)
open TypedArrayStates (Layout target targetId bufferId callbackId)
open TypedArrayBrands (Entry resolve enter)
open TypedSpan (Every every)
open TypedCtorNew (Source Made)
open TypedArrays.Callback (Plan Traversal)
open ArrayCallback (Method Invocation Trail Event)

abbrev Tokens := Lex.Tokens
def lexAll := TypedCallback.lexAll

inductive Seed where
  | count (n : Nat)
  | list (xs : Column)
  deriving Repr, Lean.ToExpr

def Seed.source : Seed → Source
  | .count n => .count n
  | .list xs => .list true xs

def Seed.cells (f : Family) : Seed → Column
  | .count n => List.replicate n (FamilyZero f)
  | .list xs => xs

theorem Seed.via (s : Seed) : s.source.via = true := by cases s <;> rfl

inductive Body where
  | fixed (x : V)
  | fresh (symbol : Bool)
  | matchArg (x : Datum)
  | count (ordinal : Nat) (thenValue otherwise : V)
  deriving Repr, Lean.ToExpr

def base := TypedCallback.sinkId + 1000

def Body.answer (prior : Nat) (args : List V) : Body → Option V
  | .fixed x => some x
  | .fresh true => some (.symbol (base+prior))
  | .fresh false => some (.object (base+prior))
  | .matchArg x => do
    let v::_ := args | none
    return flag (ArraySearch.equal .indexOf v (.primitive x))
  | .count n yes no => some (if prior+1 = n then yes else no)

theorem Body.distinct (i j : Nat) (eq : base+i = base+j) : i = j :=
  Nat.add_left_cancel eq

abbrev Memory := Heap Nat
def initial : Memory := {extra:=0}
def noBox : Assign.Boxing Nat := fun _ _ => none

def invoke (body : Body) (h : Memory) (inv : Invocation) : Option (Outcome Nat V) := do
  guard (decide (inv.callback = .object callbackId ∧ inv.thisArg = .undef))
  let v ← body.answer h.extra inv.args
  return (.normal v,{h with extra:=h.extra+1})

structure Issued (body : Body) (h : Memory) (inv : Invocation) (out : Outcome Nat V) : Prop where
  callback : inv.callback = .object callbackId
  thisArg : inv.thisArg = .undef
  bound : ∀ strict, ArrayCallback.BindsThis noBox TypedCallback.globalId h strict
    inv.thisArg (TypedCallback.Val.implicitThis.run strict) h
  answer : ∃ v, body.answer h.extra inv.args = some v ∧ out.1 = .normal v
  next : out.2 = {h with extra:=h.extra+1}

theorem issued {body : Body} {h : Memory} {inv : Invocation} {out : Outcome Nat V}
    (ok : invoke body h inv = some out) : Issued body h inv out := by
  obtain ⟨_,test,rest⟩ := unpack ok
  obtain ⟨v,reply,done⟩ := unpack rest
  cases done
  obtain ⟨who,thisArg⟩ := of_decide_eq_true (guarded test)
  refine ⟨who,thisArg,?_,⟨v,reply,rfl⟩,rfl⟩
  intro strict
  rw [thisArg]
  cases strict
  · exact .undef
  · exact .exactValue

structure Trial where
  method : Method
  body : Body
  expected : V
  count : Option Nat := none
  extra : Option V := none
  deriving Repr, Lean.ToExpr

def Trial.plan (t : Trial) (xs : Column) : Plan Nat where
  hooks := ⟨fun _ i => TypedCallback.original xs i, invoke t.body,fun _ _ _ => none⟩
  method := t.method
  receiver := targetId
  callback := callbackId
  extra := t.extra
  length := xs.length
  sink := TypedCallback.sinkId

def Trial.finished (t : Trial) (out : Trail Nat) :=
  decide (out.result = .normal t.expected) &&
    match t.count with
    | none => true
    | some n => decide (out.heap.extra = n)

def Trial.accepts (xs : Column) (t : Trial) :=
  decide (t.method.allocation xs.length = none ∧ (t.method.folds = true ∨ t.extra = none)) &&
  ((t.plan xs).quick initial).any t.finished

structure Batch where
  seed : Seed
  calls : List Trial
  deriving Repr, Lean.ToExpr

def Batch.valid (f : Family) (b : Batch) :=
  let xs := b.seed.cells f
  decide (xs.length ≤ 128 ∧ b.calls.isEmpty = false) &&
    (f.elements true).all (fun e => b.seed.source.valid e &&
      decide (b.seed.source.cells e = xs)) && b.calls.all (Trial.accepts xs)
end JsProof.Test262.TypedAnswer
