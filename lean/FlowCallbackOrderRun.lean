import FlowCallbackOrderInspect

/-!
Use successive heaps for the two conversions. The comparison reads
their two text outputs. Its success leaves the actual last heap
available to later commands.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.CallbackOrderComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Objects (Object ObjectId)
open Objects
open GeneratorMeta (V key num)
open Values (Number Text)
open SortScripts (Realm)
open CallbackOrder (Setup Sign Schedule Admitted Correct Wrote elements slots descending
  base callback method dispatch)
variable {A B : Type} {strict : Bool} {h t u : Realm} {s : Setup}
  {xs ys : List Nat} {p : CallbackOrder.Program}
open Flow.Linear.Gate (receiving)
open SearchEffects.HookFlow (load load_effect)

def run (p : CallbackOrder.Program) : Code Realm Unit :=
  (setup p.input).bind fun s =>
  (mutate s p.input p.expected).bind fun _ =>
  (inspect s.array p.expected).bind fun _ =>
  (toText s.array).bind fun left =>
  (literal p.expected).bind fun other =>
  (toText other).bind fun right =>
    require (left = right) (.done ())

theorem run_iff :
    Trace (run p) base () t ↔
      ∃ s u text j w other,
        CallbackOrder.setup p.input = some s ∧
        Wrote s p.input p.expected u ∧ CallbackOrder.stored u s.array p.expected = true ∧
        CallbackOrder.toText u s.array = some (text,j) ∧
        CallbackOrder.literal j p.expected = some (other,w) ∧
        CallbackOrder.toText w other = some (text,t) := by
  rw [run,bind_iff]
  constructor
  · rintro ⟨s,u,setupOk,rest⟩
    obtain ⟨started,rfl⟩ := setup_iff.mp setupOk
    rw [then_iff] at rest
    obtain ⟨v,changed,rest⟩ := rest
    rw [then_iff] at rest
    obtain ⟨x,checked,rest⟩ := rest
    obtain ⟨stored,rfl⟩ := inspect_iff.mp checked
    rw [bind_iff] at rest
    obtain ⟨left,j,one,rest⟩ := rest
    rw [bind_iff] at rest
    obtain ⟨other,w,created,rest⟩ := rest
    rw [bind_iff] at rest
    obtain ⟨right,y,two,rest⟩ := rest
    rw [Trace,Flow.VM.execution_iff,require_iff,Flow.Runs.done_iff] at rest
    obtain ⟨rfl,_,rfl⟩ := rest
    rw [Trace,trace_iff,toText_eq] at one two
    rw [Trace,trace_iff,literal_eq] at created
    exact ⟨s,v,left,j,w,other,started,mutate_iff.mp changed,stored,one,created,two⟩
  · rintro ⟨s,u,text,j,w,other,started,changed,stored,one,created,two⟩
    refine ⟨s,s.heap,setup_iff.mpr ⟨started,rfl⟩,
      then_iff.mpr ⟨u,mutate_iff.mpr changed,then_iff.mpr ⟨u,inspect_iff.mpr ⟨stored,rfl⟩,
        bind_iff.mpr ⟨text,j,?_,bind_iff.mpr ⟨other,w,?_,bind_iff.mpr ⟨text,t,?_,?_⟩⟩⟩⟩⟩⟩
    · rw [Trace,trace_iff,toText_eq,one]
    · rw [Trace,trace_iff,literal_eq,created]
    · rw [Trace,trace_iff,toText_eq,two]
    · rw [Trace,Flow.VM.execution_iff,require_iff,Flow.Runs.done_iff]
      exact ⟨rfl,rfl,rfl⟩

theorem observed_iff : (∃ t, Trace (run p) base () t) ↔ CallbackOrder.Observed p := by
  constructor
  · rintro ⟨t,ok⟩
    obtain ⟨s,u,text,j,w,other,steps⟩ := run_iff.mp ok
    exact ⟨s,u,text,j,other,w,t,steps⟩
  · rintro ⟨s,u,text,j,other,w,t,steps⟩
    exact ⟨t,run_iff.mpr ⟨s,u,text,j,w,other,steps⟩⟩

theorem stable (ok : Trace (run p) base () t) (strict : Bool) :
    ∃ xs ys, ArraySort.decorate descending 0 (elements p.input) = some xs ∧
      ArraySort.Stable xs ys ∧ ys.map ArraySort.Entry.value = elements p.expected ∧
      ∀ pairs, Admitted xs pairs → ∀ start : Realm,
        ∃ signs, Trace (schedule strict pairs) start signs start ∧
          Correct pairs signs ∧ signs.length = pairs.length := by
  obtain ⟨_,_,_,_,_,_,_,write,_⟩ := run_iff.mp ok
  obtain ⟨xs,ys,keyed,ordered,values,_⟩ := write.result strict
  exact ⟨xs,ys,keyed,ordered,values,fun _ allowed state => admitted keyed allowed strict state⟩

end JsProof.Test262.CallbackOrderComposition
