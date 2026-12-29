import ObjectTypedOwnKeys
import Test262TypedWindow
import Test262TypedArrayOrdinaryKeys

/-!
The ordinary projection has one representative typed view at id 0,
a concrete prototype at 1 and a shared ordinary prototype at 2.
The two fresh symbols are disjoint from the well-known symbols.
Neither shared prototype writes nor indexed storage create ordinary
own keys on the receiver.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedOwnKeys
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories)
open TypedArrayIndex (Prepared)
open TypedArrays.Keys (plan Ordinary)
open KeyedTable.Read (take word datum text Reader)
open TypedCallback (Parts FamilyZero)
open TypedCallback.Read (binding family finish nat)
open TypedSpecies (Input original)
open TypedWindow (Roster roster)
open ByteConversions (Column)
open Assignments (ascii)

open TypedArrayOrdinary (Action start Steps steps_iff)
open TypedArrayIndex (Classified classified_iff route)

inductive Style where
  | bare | words | both | hidden
  deriving Repr, Lean.ToExpr, DecidableEq

def first := Key.symbol 1024
def second := Key.symbol 1025
def answer := Datum.number (.ofNat 42)
def data := Descriptor.fresh (.primitive answer)
def closed := Descriptor.data (.primitive answer) false false false

def names : List (Key × Descriptor) :=
  [(key "test262",data),(key "ecma262",data)]

def Style.fields : Style → List (Key × Descriptor)
  | .bare => []
  | .words => names
  | .both => (first,data) :: (second,data) :: names
  | .hidden => [(first,closed),(key "test262",closed)]

def subject (s : Style) : Object :=
  {prototype:=some 1,properties:=s.fields}

def put (k : Key) (parent : Bool := false) : Action :=
  .property parent (.fixed k) (.put answer) (.normal (TypedArrayOrdinary.flag true))

def Style.shared : Style → Bool
  | .words | .both => true
  | _ => false

def prefixWrites (s : Style) : List Action :=
  if s.shared then [put (Assign.indexKey 3) true,put (key "bar") true] else []

def owner (s : Style) : Object :=
  {properties:= if s.shared then [(Assign.indexKey 3,data),(key "bar",data)] else []}

def initial (s : Style) := start.setNode 2 (owner s)

def written : Style → List Action
  | .bare | .hidden => []
  | .words => [put (key "test262"),put (key "ecma262")]
  | .both => [put first,put second,put (key "test262"),put (key "ecma262")]

def hiddenFields : Objects.Properties.Fields :=
  {value:=some (.primitive answer),enumerable:=some false}

def middle : Object := {prototype:=some 1,properties:=[(first,closed)]}

def Effects (s : Style) :=
  if s = .hidden then
    Objects.Properties.Applied (subject .bare) first hiddenFields middle ∧
    Objects.Properties.Applied middle (key "test262") hiddenFields (subject s)
  else Steps [] (initial s) (written s) ((initial s).setNode 0 (subject s))

theorem started (s : Style) : Steps [] start (prefixWrites s) (initial s) := by
  apply steps_iff.mp
  cases s <;> rfl

theorem effects (s : Style) : Effects s := by
  cases s with
  | hidden =>
    exact ⟨Objects.Properties.define_iff.mp rfl,Objects.Properties.define_iff.mp rfl⟩
  | bare => exact Steps.nil
  | words | both =>
    unfold Effects
    rw [ite_eq_right (by decide)]
    exact steps_iff.mp rfl

def checkKey (k : Key) :=
  decide (route k = some .ordinary) && decide (k.arrayIndex = none)

theorem ordinary (s : Style) :
    Ordinary (subject s) ∧
    (∀ k ∈ (subject s).creationOrder, Classified k .ordinary) ∧ (subject s).Unique := by
  have tested : (subject s).creationOrder.all checkKey = true := by cases s <;> rfl
  have facts := (checked_all _ _).mp tested
  refine ⟨fun k h => of_decide_eq_true (Bool.and_eq_true_iff.mp (facts k h)).2,
    fun k h => classified_iff.mp (of_decide_eq_true (Bool.and_eq_true_iff.mp (facts k h)).1),?_⟩
  unfold Object.Unique
  cases s <;> decide

structure Native (s : Style) : Prop where
  started : Steps [] start (prefixWrites s) (initial s)
  parent : (initial s).node 2 = some (owner s)
  initial : (TypedOwnKeys.initial s).node 0 = some (subject .bare)
  writes : Effects s
  names : Ordinary (subject s)
  classified : ∀ k ∈ (subject s).creationOrder, Classified k .ordinary
  unique : (subject s).Unique

theorem native (s : Style) : Native s :=
  ⟨started s,by cases s <;> rfl,rfl,effects s,(ordinary s).1,(ordinary s).2.1,(ordinary s).2.2⟩
end JsProof.Test262.TypedOwnKeys
