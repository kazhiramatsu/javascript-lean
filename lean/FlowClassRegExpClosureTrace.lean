import FlowClassRegExpClosureStatement

/-! The complete script equivalence holds at every pair of input and output frames, including the closure registry and literal slots, for either symbolic method. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpClosures.ClosureFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open Flow.Linear.Query (Reads)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Gate (receiving changed)
open StringScripts (World State getter proto)
open StringScripts.StringFlow (Code V OutcomeCode fire fires allocate raise)
open StringCast.CastFlow (loadPlan loadPlan_iff)
open RegExpMatch.AccessFlow (load load_effect path path_effect resolves assign assign_effect assigned)
open RegExpCursor.CursorFlow (protect protect_effect locked_iff)
open RegExpProtocol.ProtocolFlow (observe observe_iff)
open RegExpArray.ArrayFlow (create_effect)
open RegExpIterator (functionPrototype)
open Values (Datum Text)

variable {p : CallsPlan} {spec : Semantics}

theorem row_iff (ok : Implements p spec) {k x s y} :
    Runs machine (row k p s) x () y ↔ Step k spec x s y := by
  constructor
  · intro run
    cases s with
    | binding name init =>
      have defn := (receipt_iff (binding_effect name init x)).mp run
      obtain ⟨_,_,_,made,_,read⟩ := declared defn
      exact .binding defn made read
    | update name b =>
      have defn := (receipt_iff (update_effect name b x)).mp run
      obtain ⟨_,_,_,ref,made,written,read⟩ := replaced defn
      exact .update defn ref made written read
    | command =>
      obtain ⟨t,normal,rfl⟩ := heap.frame.mp run
      obtain ⟨_,exec⟩ := normal_iff.mp normal
      exact .command (action_iff.mp exec)
    | helper =>
      obtain ⟨fn,found,called⟩ := fetch_iff.mp (Runs.read_iff.mp run)
      obtain ⟨t,normal,rfl⟩ := heap.frame.mp called
      obtain ⟨_,exec⟩ := normal_iff.mp normal
      exact .helper found (invoke_iff.mp exec)
    | use => exact .use ((apply_iff ok).mp run)
    | equal =>
      obtain ⟨t,both,rfl⟩ := heap.frame.mp run
      obtain ⟨_,_,first,second⟩ := equal_iff.mp both
      exact .equal first second
  intro step
  cases step with
  | binding defn _ _ => exact (receipt_iff (binding_effect ..)).mpr defn
  | update defn _ _ _ _ => exact (receipt_iff (update_effect ..)).mpr defn
  | command did => exact heap.frame.mpr ⟨_,normal_iff.mpr ⟨_,action_iff.mpr did⟩,rfl⟩
  | helper found ran =>
    exact Runs.read_iff.mpr (fetch_iff.mpr ⟨_,found,heap.frame.mpr
      ⟨_,normal_iff.mpr ⟨_,invoke_iff.mpr ran⟩,rfl⟩⟩)
  | use applied => exact (apply_iff ok).mpr applied
  | equal first second => exact heap.frame.mpr ⟨_,equal_iff.mpr ⟨_,_,first,second⟩,rfl⟩

theorem rows_iff (ok : Implements p spec) {k x xs t} :
    Runs machine (Flow.Series.compile (row k p) xs) x () t ↔ ScriptRun k spec x xs t := by
  induction xs generalizing x with
  | nil =>
    rw [Flow.Series.empty]
    exact ⟨fun eq => by cases eq; exact .nil,fun all => by cases all; rfl⟩
  | cons s xs ih =>
    rw [Flow.Series.cons]
    constructor
    · rintro ⟨_,one,tail⟩; exact .cons ((row_iff ok).mp one) (ih.mp tail)
    intro all
    cases all with
    | cons one tail => exact ⟨_,(row_iff ok).mpr one,ih.mpr tail⟩

def Complete (k : RegExpProtocol.Kind) (p : CallsPlan) (xs : Program) : Prop :=
  ∃ t, Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (Flow.Series.compile (row k p) xs) {}) (Flow.VM.start (.done ()) t)

theorem complete_iff (ok : Implements p spec) {k xs} :
    Complete k p xs ↔ Verified k spec xs :=
  ⟨fun ⟨t,exec⟩ => ⟨t,(rows_iff ok).mp (Flow.VM.execution_iff.mp exec)⟩,
   fun ⟨t,runs⟩ => ⟨t,Flow.VM.execution_iff.mpr ((rows_iff ok).mpr runs)⟩⟩

end JsProof.Test262.RegExpClosures.ClosureFlow
