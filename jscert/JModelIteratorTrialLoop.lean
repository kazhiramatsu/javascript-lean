import JModelIteratorTrialRun
import JModelIteratorDenseDomain
import JModelIteratorDenseMethods

/-!
Each test body sees the preceding heap. The source path permits an abstract receiver while the executable path fixes that allocation. Neither path restarts the loop at a cut.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorTrial
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorTrace (Memory Cell root data localValue)
open IteratorPlan (Method staticRead)
open GeneratorMeta (V key)
open Iteration.Guard (Context Limit)
open Iteration.Helper (Request)
open IteratorTrace (Response required expose)
variable {ops : Hooks Cell} {cx : Context Cell} {m : Method} {k : Option Limit}
  {r : Record} {self arg : V} {seed : Option V} {fuel : Nat} {h t : Memory}
  {result : Objects.Completion V} {i : ObjectId}
open IteratorClosure (Field closedKey on inspect)
open IteratorConsumerVM (static_prototype)
open IteratorLimits (construct construct_eq)
variable {f : Option Field} {c j : ObjectId} {call : Calls Cell} {v : V} {b : Option Bool}
open IteratorLazy (Source Trial Failure)
open IteratorClassFields (Plain static_iff field_iff)
open IteratorPlan (Apply)
open IteratorProxyValue (customId)
variable {field : Field} {code : Failure} {source : Source} {q : Trial} {a : Apply}
  {items : List Apply} {u z : Memory}
theorem steps_iff :
    IteratorLazy.Steps source q h items u ↔ Series.Path (Projected source q) h items u := by
  refine Series.by_steps ?_ ?_
  · intros
    constructor
    · intro path; cases path; rfl
    · rintro rfl; exact .nil
  · intros
    constructor
    · intro path
      cases path with
      | cons ran tail => exact ⟨_,all_iff.mpr ran,tail⟩
    · exact fun ⟨_,ran,tail⟩ => .cons (all_iff.mp ran) tail

def schedule (source : Source) (q : Trial) := Flow.Series.compile (run source q)

theorem schedule_iff :
    Ends (schedule source q items) h () u ↔ IteratorLazy.loop source q h items = some u := by
  rw [relation,store_iff]
  suffices store (schedule source q items) h = IteratorLazy.loop source q h items from
    this ▸ Iff.rfl
  induction items generalizing h with
  | nil => rfl
  | cons a items ih =>
    rw [schedule,Flow.Series.compile,store_then,run_eq _ _ _ _ [],IteratorLazy.loop]
    exact continue_eq @ih

theorem append {xs ys : List Apply} :
    Ends (schedule source q (xs ++ ys)) h () u ↔
      ∃ t, Ends (schedule source q xs) h () t ∧ Ends (schedule source q ys) t () u :=
  Flow.Series.trace_append

theorem project_all (ran : Ends (schedule source q items) h () u) :
    Series.Path (Projected source q) h items u := by
  induction items generalizing h with
  | nil => exact Series.empty.mpr (Flow.Series.empty.mp (relation.mp ran))
  | cons a items ih =>
    obtain ⟨_,first,rest⟩ := Flow.Series.cons.mp (relation.mp ran)
    exact Series.cons.mpr ⟨_,project (relation.mpr first),ih (relation.mpr rest)⟩

open IteratorProxyValue (home)

def Original (p : IteratorLazy.Program) :=
  ∃ s h t u, Ready home (some p.trial.field) p.shared s h ∧
    Ends (IteratorDense.methods p.actions) h () t ∧ IteratorDense.Domain p.shared p.inputs ∧
    Series.Path (Projected s p.trial) t p.actions u

theorem original_iff {p : IteratorLazy.Program} : IteratorLazy.Verified p ↔ Original p :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr ready_iff.symm (and_congr IteratorDense.methods_iff.symm
      (and_congr IteratorDense.domain_iff.symm steps_iff))

theorem file {W Q R : Type} {sys : Flow.System W Q R} {w : W} {src : String} {strict : Bool} :
    IteratorLazy.Pass strict src ↔
      Accepted sys w IteratorLazy.lexAll IteratorLazy.parse strict src Original :=
  Series.file fun _ => original_iff

end JsProof.JSCert.Registered.IteratorTrial
