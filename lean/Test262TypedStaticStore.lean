import Test262TypedStaticValues

/-!
The custom constructor may return a longer, shorter or tracking view.
Selection depends on the observed length. No species equality requirement
is imposed by %TypedArray%.from or %TypedArray%.of.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedStaticStore
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedCtorProto.Read (ending)
open TypedCtorBuffer.Read (thrower)
open TypedArrays.Static (Context Input Frame Phase End Ops Runs run)
open TypedArrays.Species (number)
open Assignment.Closing (Hooks)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assign (lengthKey)


open TypedStaticGate (Method)
open TypedArrayStates (Layout targetId target bufferId)
open ByteConversions (Column atIndex)
open DataViews (History Admits Encoding Update)
open TypedArraySetup (Request)

open Iteration.Indexed (Cursor)
open TypedStaticGate (iteratorKey ordinary errorObject intrinsic concrete)
open TypedColumn (normalize image)
open TypedArrays.Static (Compatible)

open TypedArrayIndex (Snapshot region successive)
open TypedArraySetup (factories)
open DataViews (replay recorded)
open TypedStaticValues (State Memory Batch Source)

open TypedArrays.Static (Route select inspected validateResult)

def request (n : Nat) := Request.via n
def layout (n : Nat) (e : Element) (f : Factory) := (request n).layout e f
def record (n : Nat) (e : Element) (f : Factory) :=
  (layout n e f).record (.live ((request n).capacity e))

def slots (n : Nat) (e : Element) (f : Factory) (a : Ops State) : Ops State :=
  {a with
    slots:=fun h id => if h.extra.made = true ∧ id = targetId then some (layout n e f).view else none
    load:=fun _ _ => .live ((request n).capacity e)}

variable {n : Nat} {h : Memory}

theorem sized (e : Element) (ok : n ≤ 4096) : (request n).ok e = true :=
  Bool.and_eq_true_iff.mpr ⟨decide_eq_true ok,rfl⟩

theorem length (ok : n ≤ 4096) (e : Element) (f : Factory) :
    (record n e f).length = some n := by
  rw [record,layout,TypedArrayStates.Layout.record,
    TypedArrays.live_length (TypedArraySetup.in_bounds (sized e ok) f)]
  change some ((if TypedArraySetup.tracks f then none else some n).getD
    ((n*e.bytes - 0)/e.bytes)) = _
  rw [Nat.sub_zero,Nat.mul_div_cancel _ e.positive]
  cases TypedArraySetup.tracks f <;> rfl

theorem present (a : Ops State) (ok : n ≤ 4096) (made : h.extra.made = true)
    (e : Element) (f : Factory) :
    TypedArrays.validate ((slots n e f a).slots h) ((slots n e f a).load h) target =
      .normal (record n e f) := by
  refine TypedArrays.accepted_iff.mpr ⟨targetId,(layout n e f).view,(request n).capacity e,
    rfl,?_,rfl,TypedArraySetup.in_bounds (sized e ok) f,rfl⟩
  change (if h.extra.made = true ∧ targetId = targetId then _ else _) = _
  exact ite_eq_left ⟨made,rfl⟩

theorem missing (a : Ops State) {id : ObjectId}
    (bad : ¬ (h.extra.made = true ∧ id = targetId)) (e : Element) (f : Factory) :
    TypedArrays.validate ((slots n e f a).slots h) ((slots n e f a).load h) (.object id) =
      .typeError := by
  apply TypedArrays.missing_slot
  have none : (slots n e f a).slots h id = none := ite_eq_right bad
  rw [TypedArrays.read,none];rfl

theorem selection (a : Ops State) (r : Route) (ok : n ≤ 4096)
    (made : h.extra.made = true) (e : Element) (f : Factory) :
    select (slots n e f a) h r target = if n < r.size then
      .stop .validate .typeError else .poll targetId 0 r := by
  rw [select,validateResult,present a ok made,inspected,TypedArrays.Species.check,length ok]
  change (match if n < r.size then (.typeError : Objects.Completion Witness)
            else if _ then .normal (record n e f) else .typeError with
          | .normal w => Frame.poll w.id 0 r
          | .typeError => .stop .validate .typeError
          | .throwValue x => .stop .validate (.throwValue x)) = _
  rw [ite_eq_left rfl]
  by_cases small : n < r.size
  · rw [ite_eq_left small,ite_eq_left small]
  · rw [ite_eq_right small,ite_eq_right small];rfl

theorem compatible (a : Ops State) (ok : n ≤ 4096) (x y : Element) (f g : Factory) :
    Compatible (slots n x f a) (slots n y g a) := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_⟩
  intro heap r candidate
  cases candidate with
  | primitive | symbol => rfl
  | object id =>
    by_cases good : heap.extra.made = true ∧ id = targetId
    · obtain ⟨yes,rfl⟩ := good
      exact (selection a r ok yes x f).trans (selection a r ok yes y g).symm
    · rw [select,select,validateResult,validateResult,missing a good x f,missing a good y g]
end JsProof.Test262.TypedStaticStore
