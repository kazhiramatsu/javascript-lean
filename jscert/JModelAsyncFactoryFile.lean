import JModelAsyncCommands
import JModelAsyncForeign

/-!
The parsed program chooses its actual harness. Keep the nonempty
observation requirements for command lists and cross-realm trials.
A missing global is an observed ReferenceError with no writes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.FactoryScript
open Flow.Linear AsyncMachine Test262
open AsyncFactory (Instruction Policy initial helpers getValue policy)
open GeneratorMeta (World)

variable {W : Type}

def executes (w : W) : AsyncFactory.Program → Prop
  | .commands ops =>
    ops.any Instruction.observes = true ∧
    ∃ es t, Ends (Cell.right.embed (AsyncCommands.program ops))
      (w,initial (helpers ops)) es (w,t)
  | .missing =>
    Ends (Cell.right.embed (observe fun h : World => getValue h "AsyncFunction"))
      (w,initial .plain) .referenceError (w,initial .plain)
  | .intrinsic =>
    ∃ id t, Ends (Cell.right.embed AsyncConstructor.ordinary) (w,initial .ctor) id (w,t) ∧
      AsyncConstructor.ordinaryResult id t
  | .realm tests =>
    tests ≠ [] ∧ ∃ t, Ends (Cell.right.embed (AsyncRealm.Ordinary.plan tests))
      (w,AsyncFactory.Foreign.fresh) (tests.map AsyncFactory.Foreign.expected) (w,t)

theorem executes_iff {p : AsyncFactory.Program} {w : W} : executes w p ↔ AsyncFactory.Success p := by
  cases p with
  | commands ops =>
    rw [executes,AsyncFactory.Success]
    refine and_congr_right fun _ => exists_congr fun _ => exists_congr fun _ => ?_
    constructor
    · intro h
      have tr := (preserved.mp h).2
      exact ⟨AsyncCommands.ran.mp tr,AsyncCommands.observed tr⟩
    · exact fun h => preserved.mpr ⟨rfl,AsyncCommands.ran.mpr h.1⟩
  | missing =>
    rw [executes,preserved,observe_iff,AsyncFactory.Success]
    exact ⟨fun h => ⟨rfl,rfl,h.2.1⟩,fun h => ⟨rfl,h.2.2,rfl⟩⟩
  | intrinsic =>
    rw [executes,AsyncConstructor.ordinary_iff]
    refine exists_congr fun _ => exists_congr fun _ => and_congr_left fun _ => ?_
    rw [preserved,and_iff_right rfl]
  | realm tests =>
    rw [executes,AsyncFactory.Success]
    refine and_congr_right fun _ => exists_congr fun _ => ?_
    constructor
    · intro h
      have tr := (preserved.mp h).2
      exact ⟨AsyncRealm.Ordinary.exact_run.mp tr,AsyncRealm.count tr⟩
    · exact fun h => preserved.mpr ⟨rfl,AsyncRealm.Ordinary.exact_run.mpr h.1⟩

theorem file {Q R : Type} {sys : Flow.System W Q R} {w : W}
    {required : Policy} {mode : Bool} {src : String} :
    AsyncFactory.Pass required mode src ↔
    Accepted sys w AsyncFactory.lexAll AsyncFactory.parse mode src
      (fun p => policy p = some required ∧ executes w p) := by
  rw [accepted_iff]
  exact exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => executes_iff.symm

end JsProof.JSCert.Registered.FactoryScript
