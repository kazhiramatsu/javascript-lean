import JSiteDataRead

/-!
This is an accepted revised rule, with no fabricated child. Its
intermediate descriptor reply has been supplied by the caller. This
counterexample makes no claim of reachability from initial Script code.
-/
namespace JsProof.JSCert.Typed.Invariant.PropertyRead
open Concrete Total Total.Heap Values
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false

structure Exposed (cfg : Input) (g : Judgment) : Prop where
  input : InputOK g
  run : Execution.Derives cfg g
  certified : Inspection.Certified cfg g
  invalid : ¬ OutputOK g

theorem exposed (cfg : Input) {s : State} {c : Typed.Context} {v : Objects.Value}
    (hs : StateOK s.val) (hc : Context s.val c.val)
    (live : LiveValue s.val v) (bad : ¬ Value s.val (.val v)) : Exposed cfg (read s c v) := by
  have ok := admitted hs hc live
  have clean := (NoSymbols.default_iff ok).mp (execution {} s c v)
  have entry : defined (read s c v) = true := (Inspection.Open.embed (p:=fun _ => False) clean).definedGoal
  have run := execution cfg s c v
  refine ⟨ok,run,?_,fun h => bad ((exact_value hs).mp h)⟩
  exact .infer entry (.useFamily12 (.red_spec_object_get_2_data s s c recv (descriptor v) _ rfl))
    (fun _ mem => by cases mem)

theorem foreign_number (cfg : Input) (z : Int) :
    Exposed cfg (read F.state_initial_0 (F.execution_ctx_initial_1 F.false_0)
      (.primitive (.big z))) := by
  apply exposed cfg initial_typed_state (initial_typed_context (v:=false) rfl)
  · trivial
  · intro v
    cases v with | primitive p => cases p

theorem foreign_text (cfg : Input) (units : Text) (bad : ¬ Text.Representable units) :
    Exposed cfg (read F.state_initial_0 (F.execution_ctx_initial_1 F.false_0)
      (.primitive (.text units))) := by
  apply exposed cfg initial_typed_state (initial_typed_context (v:=false) rfl)
  · trivial
  · intro v
    cases v with
    | primitive p => cases p with | string _ h => exact bad h

theorem no_general_execution_preservation (cfg : Input) :
    ¬ (∀ g, InputOK g → Inspection.Certified cfg g → OutputOK g) := by
  intro all
  have h := foreign_number cfg 0
  exact h.invalid (all _ h.input h.certified)

end JsProof.JSCert.Typed.Invariant.PropertyRead
