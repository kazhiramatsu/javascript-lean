import JModelAsiHoist

/-!
A boundary between two statement lists carries both the completion
value and the storage. Preparation is shared. A closure declared by
the suffix is available when the prefix is executed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.AsiCall
open Test262 Test262.Asi.Call
open GeneratorMeta (V num key)
open Flow (Plan)
variable {s t : Memory} {old value : Option V} {p q : Script}

theorem append :
    Trace (p ++ q) old s value t ↔
      ∃ v u, Trace p old s v u ∧ Trace q v u value t := by
  induction p generalizing old s with
  | nil =>
    rw [List.nil_append]
    constructor
    · intro h
      exact ⟨_,_,trace_iff.mpr .nil,h⟩
    · rintro ⟨_,_,a,b⟩
      cases trace_iff.mp a
      exact b
  | cons l ls ih =>
    rw [List.cons_append]
    constructor
    · intro h
      cases trace_iff.mp h with
      | cons step rest =>
        obtain ⟨v,u,a,b⟩ := ih.mp (trace_iff.mpr rest)
        exact ⟨v,u,trace_iff.mpr (.cons step (trace_iff.mp a)),b⟩
    · rintro ⟨v,u,a,b⟩
      cases trace_iff.mp a with
      | cons step rest =>
        exact trace_iff.mpr (.cons step (trace_iff.mp
          (ih.mpr ⟨v,u,trace_iff.mpr rest,b⟩)))

def program (p : Script) : Task (Option V) :=
  (prepare p).bind fun _ => block p none

abbrev Evaluation (p : Script) (s : Memory) (v : Option V) (t : Memory) :=
  Flow.VM.Trace expand (Flow.VM.start (program p) s) (Flow.VM.start (.done v) t)

theorem starts :
    Evaluation p s value t ↔ ∃ u, init p = some u ∧ Trace p none u value t := by
  rw [Evaluation,Flow.VM.execution_iff,program,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,_,a,b⟩
    exact ⟨_,prepared.mp a,Flow.VM.execution_iff.mpr b⟩
  · rintro ⟨_,a,b⟩
    exact ⟨(),_,prepared.mpr a,Flow.VM.execution_iff.mp b⟩

theorem compose :
    Evaluation (p ++ q) s value t ↔
      ∃ a b c v,
        Flow.Runs machine (Flow.Series.compile install p) (globals (p ++ q)) () a ∧
        Flow.Runs machine (Flow.Series.compile install q) a () b ∧
        Trace p none b v c ∧ Trace q v c value t := by
  rw [starts]
  constructor
  · rintro ⟨b,defs,path⟩
    obtain ⟨a,left,right⟩ := Flow.Series.append.mp
      (Flow.Series.execute (sys := machine) installed |>.mpr defs)
    obtain ⟨v,c,first,last⟩ := append.mp path
    exact ⟨a,b,c,v,left,right,first,last⟩
  · rintro ⟨a,b,c,v,left,right,first,last⟩
    exact ⟨b,(Flow.Series.execute installed).mp
      (Flow.Series.append.mpr ⟨a,left,right⟩),append.mpr ⟨v,c,first,last⟩⟩

end JsProof.JSCert.Registered.AsiCall
