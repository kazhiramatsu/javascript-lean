import JModelIteratorTrapOrder
import JModelIteratorConsumerWitness

/-!
The replay retains the checked allocator. Ordinary constructor observations alone permit unrelated prior entries to change.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorTrapVM
open Test262 Objects
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open IteratorTrace (Memory Cell root Response data)
open GeneratorMeta (V key guarded)
open IteratorPlan (staticRead Method)
variable {h t u z : Memory} {i j fn target handler : ObjectId} {v self : V}
  {n : Nat} {xs args : List V} {k : Key} {answer : Response}
open IteratorTrap (Observer Graph getKey bad route link label)
open IteratorInputs (context hooks)
open IteratorShape (ordinaryFunction)
open IteratorProxy (Trap Models)
variable {c : Observer} {g : Graph} {m : Method} {d : Values.Datum}
  {p : IteratorTrap.Program} {fixed : Bool} {call : Calls Cell}
open IteratorTrap (texts)

def CompletionLog (fixed : Bool) (p : IteratorTrap.Program) (g : Graph) (h z : Memory) :=
  Setup fixed g h ∧ Invoked g h p.method p.arg z ∧ p.typeError = true ∧
    Ends (IteratorAuditLog.read g.relay.log) z (texts p.expected) z

def Plan (fixed : Bool) (p : IteratorTrap.Program) :=
  ∃ g h z, CompletionLog fixed p g h z

theorem original_iff : IteratorTrap.Verified p ↔ Plan false p :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr prepared.symm (and_congr observed.symm
      (and_congr Iff.rfl IteratorAuditLog.read_iff.symm))

theorem check_iff : Plan true p ↔ IteratorTrap.check p = true := by
  constructor
  · rintro ⟨g,h,z,made,called,threw,seen⟩
    rw [IteratorTrap.check,setup_iff.mp made]
    change (IteratorTrap.run g h p.method p.arg).any _ = true
    rw [run_iff.mp called]
    exact Bool.and_eq_true_iff.mpr ⟨threw,decide_eq_true (IteratorAuditLog.read_iff.mp seen)⟩
  · intro ok
    unfold IteratorTrap.check at ok
    cases made : IteratorTrap.setup with
    | none => rw [made] at ok; cases ok
    | some pair =>
      obtain ⟨g,h⟩ := pair
      rw [made] at ok
      change (IteratorTrap.run g h p.method p.arg).any _ = true at ok
      cases called : IteratorTrap.run g h p.method p.arg with
      | none => rw [called] at ok; cases ok
      | some z =>
        rw [called] at ok
        obtain ⟨threw,seen⟩ := Bool.and_eq_true_iff.mp ok
        exact ⟨g,h,z,setup_iff.mpr made,run_iff.mpr called,threw,
          IteratorAuditLog.read_iff.mpr (of_decide_eq_true seen)⟩

theorem conservative (ok : Plan true p) : Plan false p := by
  obtain ⟨g,h,z,made,rest⟩ := ok
  exact ⟨g,h,z,weaker made,rest⟩

namespace Prior
open IteratorConsumerVM.Example (initial)
def exactHeap := IteratorConsumerVM.Example.fresh
def changed := exactHeap.setNode 0 {}

theorem conflict : Instance false 0 initial 2 changed ∧
    Instance true 0 initial 2 exactHeap ∧ ¬ Instance true 0 initial 2 changed := by
  have valid : Instance true 0 initial 2 exactHeap := instance_iff.mpr rfl
  refine ⟨⟨changed,1,rfl,rfl,rfl,IteratorClassFields.initialized.mpr rfl⟩,valid,?_⟩
  intro bad
  have ne : changed.node 0 ≠ exactHeap.node 0 := IteratorConsumerVM.Example.conflict.2.2.2.1
  exact ne (congrArg (fun heap : Memory => heap.node 0) (AsyncMachine.unique bad valid).2)

end Prior

end JsProof.JSCert.Registered.IteratorTrapVM
