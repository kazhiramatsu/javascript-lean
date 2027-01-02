import JModelGeneratorArityStep

/-!
All declarations precede the first check. Each observation is emitted
after the associated read or destructive descriptor probe succeeds.
Adjacent segments share the complete metadata state and log order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.GeneratorCount
open Flow
open Objects Test262 GeneratorArity
open FunctionMetadataComposition (Code lower compile)

variable {call : Calls Classes.Memory} {s t : FunctionMetadata.State}
    {xs ys log : List Observation} {helper strict : Bool} {src : String} {p : GeneratorArity.Program}

def visit : List Observation → Code (List Observation)
  | [] => .done []
  | x :: rest => (step x).bind fun _ =>
    (visit rest).bind fun tail => .done (x :: tail)

abbrev Trace {A : Type} (call : Calls Classes.Memory)
    (c : Code A) (s : FunctionMetadata.State) (a : A) (t : FunctionMetadata.State) :=
  VM.Trace (lower call) (VM.start c s) (VM.start (.done a) t)

theorem visited : Trace call (visit xs) s log t ↔ Run s xs t ∧ log = xs := by
  rw [Trace,VM.execution_iff]
  induction xs generalizing s t log with
  | nil =>
    rw [visit]
    constructor
    · intro h; cases h; exact ⟨.done,rfl⟩
    · rintro ⟨h,rfl⟩; cases h; exact .done
  | cons x xs ih =>
    rw [visit,Runs.bind_iff]
    constructor
    · rintro ⟨⟨⟩,_,head,tail⟩
      obtain ⟨_,_,remaining,finished⟩ := Runs.bind_iff.mp tail
      obtain ⟨rest,rfl⟩ := ih.mp remaining
      cases finished
      exact ⟨.next (saw.mp head) rest,rfl⟩
    · rintro ⟨h,rfl⟩
      cases h with
      | next head tail =>
        exact ⟨(),_,saw.mpr head,Runs.bind_iff.mpr ⟨_,_,ih.mpr ⟨tail,rfl⟩,.done⟩⟩

theorem split_run : Run s (xs ++ ys) t ↔ ∃ mid, Run s xs mid ∧ Run mid ys t := by
  induction xs generalizing s with
  | nil =>
    constructor
    · exact fun h => ⟨_,.done,h⟩
    · rintro ⟨_,left,right⟩; cases left; exact right
  | cons x xs ih =>
    rw [List.cons_append]
    constructor
    · intro h
      cases h with
      | next head tail =>
        obtain ⟨mid,a,b⟩ := ih.mp tail
        exact ⟨mid,.next head a,b⟩
    · rintro ⟨_,left,right⟩
      cases left with
      | next head tail => exact .next head (ih.mpr ⟨_,tail,right⟩)

theorem append : Trace call (visit (xs ++ ys)) s log t ↔
    ∃ mid a b, Trace call (visit xs) s a mid ∧ Trace call (visit ys) mid b t ∧ log = a ++ b := by
  rw [visited,split_run]
  constructor
  · rintro ⟨⟨mid,left,right⟩,rfl⟩
    exact ⟨mid,xs,ys,visited.mpr ⟨left,rfl⟩,visited.mpr ⟨right,rfl⟩,rfl⟩
  · rintro ⟨_,_,_,l,r,rfl⟩
    obtain ⟨left,same⟩ := visited.mp l
    obtain ⟨right,eq⟩ := visited.mp r
    exact ⟨⟨_,left,right⟩,by rw [same,eq]⟩

def program (p : GeneratorArity.Program) : Code (List Observation) :=
  (compile (p.definitions.map GeneratorArity.Binding.command)).bind fun _ => visit p.checks

theorem executed : Trace call (program p) s log t ↔
    ∃ mid, FunctionMetadata.Runs s (p.definitions.map GeneratorArity.Binding.command) mid ∧
      Run mid p.checks t ∧ log = p.checks := by
  rw [Trace,VM.execution_iff,program,Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,_,start,done⟩
    exact ⟨_,FunctionMetadataComposition.sequence_iff.mp start,
      visited.mp (VM.execution_iff.mpr done)⟩
  · rintro ⟨_,start,tail⟩
    exact ⟨(),_,FunctionMetadataComposition.sequence_iff.mpr start,
      VM.execution_iff.mp (visited.mpr tail)⟩

def Completed (call : Calls Classes.Memory) (helper : Bool) (p : GeneratorArity.Program) :=
  p.matches helper = true ∧ ∃ t, Trace call (program p) {} p.checks t

theorem completed : Completed call helper p ↔ Passed helper p := by
  constructor
  · rintro ⟨kind,t,run⟩
    obtain ⟨mid,start,last,_⟩ := executed.mp run
    exact ⟨kind,mid,t,start,last⟩
  · rintro ⟨kind,mid,t,start,last⟩
    exact ⟨kind,t,executed.mpr ⟨mid,start,last,rfl⟩⟩

theorem file (dispatch : Calls Classes.Memory) :
    Accepted (plain (lower dispatch)) {} lexAll parse strict src (Completed dispatch helper) ↔
      GeneratorArity.Pass helper strict src := by
  rw [accepted_iff,GeneratorArity.Pass]
  exact exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl completed)

end JsProof.JSCert.Registered.GeneratorCount
