import FlowClassStringSurfaceStep
import FlowSeries

/-! Both profiles share the complete trace. The syntax and the
    observable actions determine whether a property helper is required. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringSurface.SurfaceFlow
open Objects
open Flow.Linear (effect sequence machine expectTrue Confirms fetch insist)
open Flow.Linear.Gate (receiving allowed)
open Flow.Linear.Commands (receipt)
open StringScripts (World State getter)
open StringScripts.StringFlow (Code V fire fires)
open StringLocked.LockedFlow (data data_iff probe probe_iff delete_modes)
open StringLocked (Locked)
open StringMutation.MutationFlow (resolve resolve_effect requireObject object_iff inherited
  inherited_effect assign assign_iff)
open StringRaw.RawFlow (store store_iff)
open RegExpMatch.AccessFlow (load)
open Values (Text)

def Trace (x : World) (xs : Program) (t : World) : Prop :=
  Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (Flow.Series.compile row xs) x) (Flow.VM.start (.done ()) t)

theorem trace_iff {x xs t} : Trace x xs t ↔ Runs x xs t := by
  rw [Trace,Flow.VM.execution_iff]
  induction xs generalizing x with
  | nil =>
    rw [Flow.Series.empty]
    exact ⟨fun eq => by cases eq; exact .done,fun all => by cases all; rfl⟩
  | cons s xs ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨_,one,tail⟩; exact .cons (row_iff.mp one) (ih.mp tail)
    intro all
    cases all with
    | cons one tail => exact ⟨_,row_iff.mpr one,ih.mpr tail⟩

theorem append {x xs ys t} : Trace x (xs ++ ys) t ↔ ∃ u, Trace x xs u ∧ Trace u ys t :=
  Flow.Series.trace_append

def Complete (helper : Bool) (xs : Program) : Prop :=
  xs.any Action.helper = helper ∧ xs.any Action.observation = true ∧
    ∃ t, Trace StringCreation.initial xs t

theorem complete_iff {helper xs} : Complete helper xs ↔ Valid helper xs :=
  ⟨fun ⟨a,b,t,ran⟩ => ⟨a,b,t,trace_iff.mp ran⟩,fun ⟨a,b,t,ok⟩ => ⟨a,b,t,trace_iff.mpr ok⟩⟩

def Pass (helper strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (StringCreationScan.lexCut a b) strict effective ts ∧
    parseAs helper ts = some p ∧ Complete helper p

theorem pass_iff {strict effective} :
    Pass false strict effective ↔ StringSurface.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

theorem helper_iff {strict effective} :
    Pass true strict effective ↔ StringSurfaceHelper.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.StringSurface.SurfaceFlow
