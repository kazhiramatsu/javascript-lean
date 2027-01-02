import FlowClassRegExpMirrorRealm

/-! Install the two new original slots over any ambient slot map.
    Compare fields by evaluating the copied receiver first, then
    the original, using a common renderer and the post-copy heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpIdentity.IdentityFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine expectTrue)
open StringScripts (World)
open StringScripts.StringFlow (Code V)
open RegExpModifier (Source ctorName entered createRx)
open RegExpModifier.ModifierFlow (createPlan create_iff scopeAfter reconstruct)
open RegExpMatch.AccessFlow (check_effect checked assign assign_effect assigned)
open RegExpContext.ContextFlow (Plan heapCell)
open StringFlags (Realm Scope)
open RegExpCopy (Pair Cloned cloned)
open RegExpCopy.CopyFlow (Represents choose choose_iff identity_native identity_ctor clone clone_iff)
open RegExpCoercion.CoerceFlow (undefinedPlan undefined_iff)
open RegExpUndefined (Form initial)
open PrimitiveHome (key)

open RegExpObservation (Field EqualAll)
open RegExpObservation.FieldFlow (obtainField obtain_iff)
open RegExpDisplay (Original Slots Render)

def install (x : Original) (prior : Slots) (i j : ObjectId) : Slots :=
  fun k => if k = i ∨ k = j then some x else prior k

def compareField (r : Realm) (slots : Slots) (render : Render) (i j : ObjectId)
    (field : Field) : Code Unit :=
  (obtainField r slots render j field).bind fun
    | .normal left => (obtainField r slots render i field).bind fun
      | .normal right => expectTrue (decide (left = right))
      | _ => .blocked "abrupt original read"
    | _ => .blocked "abrupt copy read"

def compareFields (r : Realm) (slots : Slots) (render : Render) (i j : ObjectId)
    (fields : List Field) := Flow.Series.compile (compareField r slots render i j) fields

theorem compare_all {r i j x fields} (rows : EqualAll r i j x fields)
    {slots : Slots} (old : slots i = some x) (fresh : slots j = some x) (render : Render) :
    Runs machine (compareFields r slots render i j fields) r.heap () r.heap := by
  induction rows with
  | done => exact .done
  | cons eq _ ih =>
    obtain ⟨left,right⟩ := eq slots old fresh render
    exact .bind (.bind (obtain_iff.mpr left) (.bind (obtain_iff.mpr right)
      ((Flow.Linear.Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩))) ih

def mirror (s : Source) (f : Form) (fields : List Field) (prior : Slots) (render : Render) :
    Plan Unit :=
  (clone (undefinedPlan f) ⟨s,none⟩).bind fun a =>
    heapCell.embed (compareFields a.final (install (original s) prior a.i a.j)
      render a.i a.j fields)

theorem mirror_iff {s f fields} :
    (∀ prior render, ∃ t, Runs machine (mirror s f fields prior render) (initial f) () t) ↔
      Mirrored s f fields := by
  constructor
  · intro all
    obtain ⟨t,ran⟩ := all (fun _ => none) (fun _ => [])
    obtain ⟨a,_,first,_⟩ := Runs.bind_iff.mp ran
    obtain ⟨direct,seen,_⟩ := (clone_iff (argument f) (identity_native f)).mp first
    have made := cloned (direct.records (identity_native f))
    exact ⟨a,made,seen,RegExpObservation.realized ..,all_read made fields⟩
  rintro ⟨a,made,evaluated,_,_⟩ prior render
  let b := RegExpCopy.CopyFlow.rebuild (initial f).scope ⟨s,none⟩ a
  obtain ⟨path,fresh,_⟩ := RegExpCopy.CopyFlow.replay (argument f) (identity_native f) made evaluated
  refine ⟨b.final,.bind path (heapCell.frame.mpr ⟨b.final.heap,?_,rfl⟩)⟩
  exact compare_all (all_read fresh fields) (ite_eq_left (.inl rfl)) (ite_eq_left (.inr rfl)) render

end JsProof.Test262.RegExpIdentity.IdentityFlow
