import FlowTypedTransformSetup
import FlowTypedTransformAccess

/-! Repeat in source order. The saved pair for each call contains the
ordinary species heap and the exact byte-write history returned by
that call. The destination getter and expected value inspect this
same result. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedTransformComposition
open TypedTransform
open GeneratorMeta (V flag)
open Values (Datum)
open TypedArrayStates (Layout target targetId callbackId)
open TypedArrayFamily (Family Factory Features)
open TypedArrayIndex (Snapshot)
open Objects.TypedArrays (Element Witness)
open Objects.DataViews (Bytes History)
open ByteConversions (Column)
open TypedSpeciesDefault (fresh)
open Flow.Linear (Code effect require require_iff ask ask_iff)
open Flow (Runs)
open DataViewFlow (Trace)
variable {q : Trial} {b : TypedTransform.Body} {xs ys : Column}
  {e : Element} {le : Bool} {f : Factory} {mem : Bytes} {l : Layout} {n : Nat}
  {a : Snapshot} {x y : Datum} {v : V} {i : Nat} {s t : Objects.DataViews.History} {w : Witness}
  {mapped : Bool} {area : Area} {p : TypedTransform.Program}
open TypedAnswerComposition (Opened opened_iff each_iff)
open TypedStorage (Copied copied_iff)
open TypedCtorNewComposition (expect expect_iff)
variable {cap : Nat} {qs rs : List Trial}

theorem agrees {goal : TypedTransform.Check} :
    Trace (expect (goal.agrees xs ys = true)) () () () ↔ goal.Holds xs ys := by
  rw [expect_iff]
  cases goal <;> rw [Check.agrees,Check.Holds]
  · exact ⟨fun _ => True.intro,fun _ => rfl⟩
  all_goals rw [decide_eq_true_eq]

def Observed (q : Trial) (area : Area) (a : Snapshot) (xs : Column)
    (l : Layout) (cap : Nat) (ys : Column) (endState : TypedSpecies.Memory × Journal) :=
  endState.1 = Projection.after q.extra ∧ Shape q.extra ∧ Opened q.opening l cap ∧
  q.goal.area = area ∧ (a.record.id ≠ TypedSpecies.resultId ∧
    a.record.view.buffer ≠ TypedSpecies.outputBuffer) ∧
  Copied a.record.view.element ys.length a.little ys ys endState.2 ∧
  Results l cap ys.length ∧ Trace (expect (q.goal.agrees xs ys = true)) () () ()

def Trials (area : Area) (a : Snapshot) (xs : Column) (l : Layout) (cap : Nat) (qs : List Trial) :=
  Flow.Independent.Trace engine.expand (Projection.start,[]) (task a xs)
    (fun q => Observed q area a xs l cap) qs

theorem trials_iff :
    Trials area a xs l cap qs ↔ TypedSpan.Every (fun q => Completed q area a xs l cap) qs := by
  rw [Trials,Flow.Independent.trace_iff,each_iff]
  constructor
  · intro all q pos
    obtain ⟨ys,⟨h,t⟩,run,checks⟩ := all q pos
    obtain ⟨eq,_,opened,kind,independent,copied,result,goal⟩ := checks
    change h = Projection.after q.extra at eq
    cases eq
    obtain ⟨tag,order⟩ := task_iff.mp run
    exact ⟨opened_iff.mp opened,tag,kind,independent,
      ys,t,order,copied_iff.mp copied,results_iff.mp result,agrees.mp goal⟩
  · intro all q mem
    have old := all q mem
    obtain ⟨ys,t,order,stored,result,goal⟩ := old.answer
    exact ⟨ys,(Projection.after q.extra,t),task_iff.mpr ⟨old.setup,order⟩,
      rfl,shape_iff.mpr (Projection.same_kind q.extra),opened_iff.mpr old.openCall,
      old.harness,old.freshId,copied_iff.mpr stored,results_iff.mpr result,agrees.mpr goal⟩

theorem append_iff : Trials area a xs l cap (qs ++ rs) ↔
    Trials area a xs l cap qs ∧ Trials area a xs l cap rs := Flow.Independent.append_iff

end JsProof.Test262.TypedTransformComposition
