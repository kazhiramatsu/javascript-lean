import FlowCallerPolicyRoute

/-!
The frame stack starts empty for each Script. Running the caller
body preserves all initial log entries and gives a unique final log.
The alternate opaque policy conceals strict callers yet can still
fail a guarded assertion, separating that assumption from success.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.CallerPolicyComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open GeneratorMeta (V key str num)
open Values (Text)
open Objects (Object ObjectId Heap Calls)
open FunctionAccess (Store Log property receiver readEvent)
open CallerPolicy (Policy Answer Mode Kind Form Via Arg Stack Site SourceKind End
  ordinary localStrict memory opOf getter Access Reads Execution plainResult activeResult)
open StrictCallerComposition (Reply Action)
variable {h t : Store} {pol : Policy} {form : Form} {start log : Log}
  {m : Mode} {p : CallerPolicy.Program} {out : End} {reply : Reply}

open CallerPolicy (deliver)

def run (pol : Policy) (form : Form) : Code Store End :=
  (isolate ([] : Stack) (build form)).bind fun active =>
    (route form (readBody pol form active.2)).bind fun result =>
      .done (deliver form result)

theorem run_eq (pol : Policy) (form : Form) (start : Log) :
    effect (run pol form) (memory pol form start) =
      some (deliver form (CallerPolicy.read pol form start).1,
        memory pol form (CallerPolicy.read pol form start).2) := by
  rw [run,sequence,isolate_eq,store_effect,build_eq,List.append_nil]
  dsimp only [Bind.bind,Option.bind,Option.map]
  rw [sequence,route_eq,readBody_eq]
  dsimp only [Bind.bind,Option.bind,Option.map,after]
  rw [delivered]
  rfl

theorem run_iff :
    Trace (run pol form) (memory pol form start) out t ↔
      deliver form (CallerPolicy.read pol form start).1 = out ∧
      memory pol form (CallerPolicy.read pol form start).2 = t := by
  rw [Trace,trace_iff,run_eq,Option.some.injEq,Prod.mk.injEq]

def Executes (pol : Policy) (form : Form) (out : End) : Prop :=
  ∃ t, Trace (run pol form) (memory pol form []) out t

theorem execution_iff : Executes pol form out ↔ Execution pol form out := by
  rw [CallerPolicy.execution_iff]
  constructor
  · rintro ⟨_,steps⟩;exact (run_iff.mp steps).1
  · intro eq; exact ⟨_,run_iff.mpr ⟨eq,rfl⟩⟩

theorem outcome {A : Type} (tail : End → Code Store A) (pol form start) :
    effect ((run pol form).bind tail) (memory pol form start) =
      effect (tail (deliver form (CallerPolicy.read pol form start).1))
        (memory pol form (CallerPolicy.read pol form start).2) := by
  rw [sequence,run_eq];rfl

theorem opaque_fails (guarded : form.guardOr = true) (sloppy : form.leaf = .sloppy) :
    CallerPolicy.Conceals .opaque ∧ Executes .opaque form .assertionFailed := by
  obtain ⟨h,finished⟩ := CallerPolicy.opaque_fails guarded sloppy
  exact ⟨h,execution_iff.mpr (CallerPolicy.execution_iff.mpr finished)⟩

end JsProof.Test262.CallerPolicyComposition
