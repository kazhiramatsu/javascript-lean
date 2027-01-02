import JModelIteratorRelayDrive

/-!
Both template profiles share the same run. The profile chooses between itemwise comparison and joining the resulting log strings.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorForwarding
open Test262 Objects
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorTrace (Memory Cell root Response data)
open GeneratorMeta (V key guarded)
open IteratorPlan (staticRead Method)
variable {h t u z : Memory} {i j fn target handler : ObjectId} {v self : V}
  {n : Nat} {xs args : List V} {k : Key} {answer : Response}
open IteratorTrap (Observer Graph)
open IteratorInputs (hooks)
open IteratorShape (ordinaryFunction fromId)
open IteratorProxy (Trap Models)
open IteratorRelay (Mode)
open Keyed.Constructor (nextKey)
open Assignment.Closing (returnKey)
open Iteration.From (Handle)
open Iteration.Helper (Request)
open IteratorFrom (cfg)
variable {c : Observer} {g : Graph} {s : IteratorRelay.State} {mode : Mode}
  {w : Handle} {p : IteratorRelay.Program} {fixed : Bool} {q : Request} {qs : List Request}
open IteratorRelay (agree Agrees usesCompare check Verified)

theorem agrees_iff {expected : IteratorRelay.Expected} :
    Agrees xs expected ↔ agree xs expected = true := by
  refine ⟨?_,IteratorRelay.agrees⟩
  cases expected with
  | items want => exact fun eq => decide_eq_true eq
  | joined sep want =>
    rintro ⟨ss,extracted,same,small⟩
    rw [agree,extracted]
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true same,decide_eq_true small⟩

def Plan (p : IteratorRelay.Program) :=
  ∃ s w u xs, Run p s w u xs ∧ Agrees xs p.expected

theorem original_iff : Verified p ↔ Plan p := by
  constructor
  · rintro ⟨s,h,w,t,u,xs,start,created,ran,read,agrees⟩
    exact ⟨s,w,u,xs,⟨h,t,setup_iff.mpr start,convert_iff.mpr created,
      drive_iff.mpr ran,IteratorAuditLog.read_iff.mpr read⟩,agrees⟩
  · rintro ⟨s,w,u,xs,⟨h,t,start,created,ran,read⟩,agrees⟩
    exact ⟨s,h,w,t,u,xs,setup_iff.mp start,convert_iff.mp created,
      drive_iff.mp ran,IteratorAuditLog.read_iff.mp read,agrees⟩

theorem check_iff : Plan p ↔ check p = true := by
  refine ⟨?_,fun ok => original_iff.mp (IteratorRelay.verified ok)⟩
  rintro ⟨s,w,u,xs,⟨h,t,start,created,ran,read⟩,agrees⟩
  rw [check,IteratorRelay.compare,setup_iff.mp start]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [convert_checked.mp created]
  dsimp only [Option.bind_some]
  rw [drive_checked.mp ran,Option.bind_some,IteratorAuditLog.read_iff.mp read,
    Option.bind_some,agrees_iff.mp agrees]
  rfl

theorem file {W Q R : Type} {sys : Flow.System W Q R} {w : W} {src : String}
    {profile strict : Bool} :
    IteratorRelay.Pass profile strict src ↔
      Accepted sys w IteratorRelay.lexAll IteratorRelay.parse strict src
        (fun p => usesCompare p = profile ∧ Plan p) :=
  Series.file (before := fun p => usesCompare p = profile ∧ Verified p)
    (fun _ => and_congr Iff.rfl original_iff)

end JsProof.JSCert.Registered.IteratorForwarding
