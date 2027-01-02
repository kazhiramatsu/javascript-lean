import JModelIteratorInputsInvoke
import JModelSeries

/-!
Check the invalid-hook bit and the requested observation at the state of each individual statement. A suspended result must refer to a frame that has never been resumed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorInputVM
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
open IteratorTrace (Response required expose)
variable {ops : Hooks Cell} {cx : Context Cell} {m : Method} {k : Option Limit}
  {r : Record} {self arg : V} {seed : Option V} {fuel : Nat} {h t : Memory}
  {result : Objects.Completion V} {i : ObjectId}
open IteratorInputs (Atom Request Wanted Statement first second hooks)
open IteratorApply (heap demand demand_iff dispatch dispatch_iff)
open IteratorPlan (iterProto)
variable {q : Request} {s u z : IteratorApply.Env} {v : V} {xs : List V}
variable {w : Wanted} {cmd : IteratorInputs.Statement} {cs : List IteratorInputs.Statement}

theorem result_iff :
    IteratorInputs.checkResult w (result,u) = true ↔ IteratorInputs.Observed w (result,u) := by
  refine ⟨IteratorInputs.observed,?_⟩
  intro seen
  cases seen with
  | rejected => rfl
  | same => rw [IteratorInputs.checkResult,Test262.Properties.same_iff]
  | lazy suspended =>
    rw [IteratorInputs.checkResult,suspended]

def validate (w : Wanted) (exit : Objects.Completion V) :
    Code IteratorApply.Env (Objects.Completion V) :=
  .read fun s =>
    insist (!(data s.heap).invalid) <|
      insist (IteratorInputs.checkResult w (exit,s)) (.done exit)

theorem validate_iff {exit : Objects.Completion V} :
    Ends (validate w exit) s result u ↔
      (data s.heap).invalid = false ∧ IteratorInputs.Observed w (exit,s) ∧ exit = result ∧ s = u := by
  rw [validate,relation,Flow.Runs.read_iff,← relation,AsyncMachine.checked,
    Bool.not_eq_true',AsyncMachine.checked,result_iff,relation,Flow.Runs.done_iff]

def observation (s : IteratorApply.Env) (cmd : IteratorInputs.Statement) (u : IteratorApply.Env) :=
  ∃ result, Projected s cmd.request result u ∧ Ends (validate cmd.want result) u result u

theorem steps :
    IteratorInputs.Steps s cs u ↔ Series.Path observation s cs u := by
  refine Series.by_steps ?_ ?_
  · intros
    constructor
    · intro h; cases h; rfl
    · rintro rfl; exact .nil
  · intros
    constructor
    · intro path
      cases path with
      | cons invoked clean seen tail =>
        exact ⟨_,⟨_,projected_iff.mpr invoked,validate_iff.mpr ⟨clean,seen,rfl,rfl⟩⟩,tail⟩
    · rintro ⟨t,⟨v,call,valid⟩,remaining⟩
      obtain ⟨clean,seen,_,_⟩ := validate_iff.mp valid
      exact .cons (projected_iff.mp call) clean seen remaining

def Original (p : IteratorInputs.Program) :=
  ∃ s u, Ends (setup p.setup) initial () s ∧ Series.Path observation s p.commands u

theorem original_iff {p : IteratorInputs.Program} : IteratorInputs.Verified p ↔ Original p :=
  exists_congr fun _ => exists_congr fun _ => and_congr setup_iff.symm steps

theorem file {W Q R : Type} {sys : Flow.System W Q R} {w : W} {src : String} {strict : Bool} :
    IteratorInputs.Pass strict src ↔
      Accepted sys w IteratorInputs.lexAll IteratorInputs.parse strict src Original :=
  Series.file fun _ => original_iff

end JsProof.JSCert.Registered.IteratorInputVM
