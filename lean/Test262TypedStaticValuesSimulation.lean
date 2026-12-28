import Test262TypedStaticValuesRealm

/-!
The only slot observer in this machine inspects the fresh target's
brand and length. Every active element kind accepts exactly the same
capacity requests, even when the required byte counts differ. The
actual committed values are checked per kind in a separate pass.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedStaticValues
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


open TypedArrays.Static (Route select inspected validateResult)

variable {b : Batch} {e : Element} {h : Memory}

theorem size (e : Element) (ok : b.input.size ≤ 4096) : (q b).ok e = true :=
  Bool.and_eq_true_iff.mpr ⟨decide_eq_true ok,rfl⟩

theorem extent (e : Element) (ok : b.input.size ≤ 4096) :
    (receipt b e).length = some b.input.size :=
  TypedArrays.live_length (TypedArraySetup.in_bounds (size e ok) .passthrough)

theorem present (ok : b.input.size ≤ 4096) (made : h.extra.made = true) (e : Element) :
    TypedArrays.validate ((ops b e).slots h) ((ops b e).load h) target = .normal (receipt b e) := by
  refine TypedArrays.accepted_iff.mpr
    ⟨targetId,(layout b e).view,(q b).capacity e,rfl,?_,rfl,
      TypedArraySetup.in_bounds (size e ok) .passthrough,rfl⟩
  change (if h.extra.made = true ∧ targetId = targetId then _ else _) = _
  exact ite_eq_left ⟨made,rfl⟩

theorem missing {id : ObjectId} (bad : ¬ (h.extra.made = true ∧ id = targetId)) (e : Element) :
    TypedArrays.validate ((ops b e).slots h) ((ops b e).load h) (.object id) = .typeError := by
  apply TypedArrays.missing_slot
  have none : (ops b e).slots h id = none := ite_eq_right bad
  rw [TypedArrays.read,none];rfl

theorem expected (r : Route) (ok : b.input.size ≤ 4096) (made : h.extra.made = true)
    (e : Element) : select (ops b e) h r target = if b.input.size < r.size then
      .stop .validate .typeError else .poll targetId 0 r := by
  rw [select,validateResult,present ok made,inspected,TypedArrays.Species.check,extent e ok]
  change (match if b.input.size < r.size then (.typeError : Objects.Completion Witness)
            else if _ then .normal (receipt b e) else .typeError with
          | .normal w => Frame.poll w.id 0 r
          | .typeError => .stop .validate .typeError
          | .throwValue x => .stop .validate (.throwValue x)) = _
  rw [ite_eq_left rfl]
  by_cases small : b.input.size < r.size
  · rw [ite_eq_left small,ite_eq_left small]
  · rw [ite_eq_right small,ite_eq_right small];rfl

theorem compatible (ok : b.input.size ≤ 4096) (a e : Element) :
    Compatible (ops b a) (ops b e) := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_⟩
  intro h r candidate
  cases candidate with
  | primitive | symbol => rfl
  | object id =>
    by_cases good : h.extra.made = true ∧ id = targetId
    · obtain ⟨yes,rfl⟩ := good
      exact (expected r ok yes a).trans (expected r ok yes e).symm
    · rw [select,select,validateResult,validateResult,missing good a,missing good e]

theorem stepped {id : ObjectId} {state : Memory} (done : advance h = (.normal (.object id),state)) :
    ∃ t, Iteration.Indexed.Step (Iteration.Indexed.plain proto) ⟨h,h.extra.cursor⟩ (id,t) ∧
      Iteration.Indexed.resume25 proto ⟨h,h.extra.cursor⟩ = some (id,t) ∧
      state = {t.heap with extra := {t.heap.extra with cursor := t.cursor}} := by
  rw [advance] at done
  dsimp only at done
  cases hit : Iteration.Indexed.next (Iteration.Indexed.plain proto) ⟨h,h.extra.cursor⟩ with
  | none => rw [hit] at done;cases done
  | some p =>
    obtain ⟨_,t⟩ := p
    rw [hit] at done
    cases done
    have step := Iteration.Indexed.step_iff.mp hit
    exact ⟨t,step,Iteration.Indexed.pure_step.mpr step,rfl⟩

def Lookup (b : Batch) :=
  let h := initial b.input
  let i := TypedStaticGate.Id.typed
  let method := b.input.method
  Get (call b) h i (key method.name) (.object i) h.nodes.length
    (.normal (.object method.id),h)

theorem lookup (b : Batch) : Lookup b := by
  unfold Lookup
  dsimp only
  cases b.input.method <;> exact get_iff.mpr rfl

theorem created {id args v t} (ok : construct b h id args = some (.normal v,t)) :
    id = b.ctor ∧ args = [number b.input.size] ∧ h.extra.made = false ∧
    h.nodes.length ≤ targetId ∧ v = target ∧ t.extra.made = true ∧
    t.extra.count = if b.custom then h.extra.count+1 else h.extra.count := by
  unfold construct at ok
  obtain ⟨_,selected,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,fresh,last⟩ := Assign.bind_some_iff.mp ok
  unfold guard at selected fresh
  split at selected
  case isFalse => cases selected
  rename_i chosen
  split at fresh
  case isFalse => cases fresh
  rename_i shape
  cases last
  exact ⟨chosen.1,chosen.2,shape.1,shape.2,rfl,rfl,rfl⟩

end JsProof.Test262.TypedStaticValues
