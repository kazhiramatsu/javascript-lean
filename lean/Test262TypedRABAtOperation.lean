import Test262TypedRABAtSyntax
import Test262TypedRangeRealm

/-!
ECMA-262 (2025) §23.2.3.1. Capture length through ValidateTypedArray,
convert the index, then read via the current indexed property. The source's
Convert call is bypassed on an invalid receiver.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABAt
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Witness)
open TypedArrays.Relative (CheckedAt)
open DataViews (Bytes zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Image Region Name owner extent)
open IteratorRegrow (Views)
open IteratorResizeCallback (State Memory cells normalize emitted)
open IteratorSearch (Edit start update argument)
open IteratorAt (Context Shrink)
open IteratorStable (Setup Action Engine Mutation)
open KeyedTable.Read (take text word datum Reader number)
open IteratorResize.Read (nat width site name throwing)
open TypedRABCallback (validated)
open TypedArrayBrands (Entry resolve)

def slot : Entry := ⟨3,.prototype,"at",1,.validate⟩
def Dispatched (r : Region) (e : Element) (b : Block) :=
  TypedRange.Lookup "at" slot ⟨e,r.offset * e.bytes,r.count⟩ (.live b.size)

theorem dispatch (r : Region) (e : Element) (b : Block) : Dispatched r e b := by
  have resolved : resolve .prototype "at" = some slot := rfl
  exact ⟨(TypedArrayStates.inherited_method resolved _ (.live b.size) []).1,
    fun xs => (TypedArrayStates.inherited_method resolved _ _ xs).2⟩

variable {vs : Views} {r : Region} {s : Buffer} {e : Element} {le : Bool} {b : Block}
  {t : Memory} {a : Context} {n : Nat} {arg : V} {x : Number}

theorem rechecked (size : (a.region.record a.kind a.before).length = some n)
    (bound : n ≤ 8)
    (converted : a.edit.convert start arg = some (.normal (ArraySearch.truncate x),t)) :
    CheckedAt a.ops (a.region.record a.kind a.before).length start owner arg
      (.normal (a.result t n x),t) := by
  rw [size,CheckedAt]
  refine Outcome.Follows.normal converted ?_
  rw [Context.result]
  cases hit : ArrayRange.index n (ArraySearch.truncate x) with
  | none => exact .outside hit
  | some k =>
    have lt := ArrayRange.index_lt hit
    have small := Nat.lt_of_lt_of_le lt (Nat.le_trans bound (by decide : 8 ≤ Arrays.maxLength))
    exact .inside hit lt (IteratorAt.read_key small)

def test (vs : Views) (s : Buffer) (q : Query) :=
  let r := vs.get q.view
  match r.length s.size with
  | none => q.answer.isNone
  | some _ => decide (q.answer = some (IteratorAt.observed r s q.relative))

def call (r : Region) (e : Element) (le : Bool) (b : Block) (x : Number) (v : Objects.Completion V) :=
  CheckedAt (IteratorAt.plain r e le b).ops (r.record e b).length start owner
    (.primitive (.number x)) (v,start)

inductive Answer (r : Region) (e : Element) (le : Bool) (b : Block) (x : Number) :
    Option Datum → Prop
  | invalid (rejected : validated (r.record e b) = .typeError)
      (failed : call r e le b x .typeError) : Answer r e le b x none
  | normal {d v} (accepted : validated (r.record e b) = .normal (r.record e b))
      (returned : call r e le b x (.normal v)) (converted : normalize v = some d) :
      Answer r e le b x (some d)

structure Inspected (vs : Views) (e : Element) (le : Bool) (s : Buffer) (b : Block)
    (q : Query) : Prop where
  image : Image e le s b
  helper : ∀ derived n, IteratorLocate.helper e derived n = some (emitted (format e).big n)
  lookup : Dispatched (vs.get q.view) e b
  answer : Answer (vs.get q.view) e le b q.relative q.answer

theorem inspected {q : Query} (image : Image e le s b) (ok : test vs s q = true) :
    Inspected vs e le s b q := by
  refine ⟨image,IteratorLocate.helper_kind e,dispatch ..,?_⟩
  let r := vs.get q.view
  let a := IteratorAt.plain r e le b
  unfold test at ok
  dsimp only at ok
  cases len : (vs.get q.view).length s.size with
  | none =>
    have invalid : ((vs.get q.view).record e b).length = none :=
      Eq.trans (IteratorResize.measured image) len
    rw [len] at ok
    cases eq : q.answer with
    | some => rw [eq] at ok;cases ok
    | none =>
      refine .invalid (TypedRABStable.invalid image len).2 ?_
      rw [call,invalid,CheckedAt]
  | some n =>
    rw [len] at ok
    have answer : q.answer = some (IteratorAt.observed r s q.relative) := of_decide_eq_true ok
    rw [answer]
    have captured : (r.record e b).length = some (cells r s) := by
      rw [IteratorResize.measured image,cells,show r.length s.size = some n from len]
      rfl
    have limit := Nat.le_trans (IteratorLocate.bound r s) image.bound
    exact .normal (TypedSpeciesDefault.valid_result captured)
      (rechecked (a:=a) captured limit (IteratorSearch.numeric a.edit start q.relative))
      (IteratorAt.normalized image)

def engine (vs : Views) : Engine Query := ⟨test vs,Inspected vs,fun image ok => inspected image ok⟩
end JsProof.Test262.TypedRABAt
