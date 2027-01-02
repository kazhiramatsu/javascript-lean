import JModelArrayBoundarySchedule
import JModelArrayLockVisit
import Test262ArrayBoundaryPush

/-!
Locked push uses ordinary Set with the array as receiver. Its false
Boolean report becomes a TypeError in the array method. The full
reservation and the committed prefix are distinct observations.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayBoundaryVM
open Objects Arrays
open Objects.Arrays.Locked (pushOps request Ready realm)
open Assign (indexKey lengthKey)
open Integrity (close)
open Test262.ArrayBoundary (Push)
open ArrayLengthVM (Run fire dispatched Read read_iff)
open ArrayLockVM (Visits visits_iff prevent prevent_iff)
open Test262.ArrayLocked (Factory Made)
open Flow.EditSchedule (Models Methods)
open Flow.Linear (machine)
variable {S : Type} {p : Push} {f : Factory} {call : Calls S}

def methods (call : Calls S) : Methods S Empty Empty :=
  { ArrayMethods.edit (pushOps call) with
    put := fun i k v => .read fun h =>
      Flow.Coercion.transform
        (Flow.OrdinaryAccess.set (fire call) i k v (.object i) h.nodes.length) Locked.reject }

theorem modeled (call : Calls S) : Models machine (methods call) (pushOps call) := by
  have defaultMethods := ArrayMethods.edit_ok (sys:=machine) (pushOps call)
  refine ⟨defaultMethods.base,defaultMethods.allocate,defaultMethods.create,?_,defaultMethods.erase⟩
  intro i k v h r t
  exact Flow.Runs.read_iff.trans (Flow.ObjectEffect.map
    (Flow.OrdinaryAccess.set_iff (dispatched call) i k v (.object i) h.nodes.length) Locked.reject)

def ClosedPush (p : Push) (f : Factory) :=
  ∃ o, Made f o ∧ Ready o f.size ∧
    ∀ {S : Type} (s : S) (call : Calls S),
      let h := realm s (close o)
      Run (prevent 2) (realm s o) (.normal true,h) ∧
      Read call h 2 lengthKey (.object 2) h.nodes.length
        (.normal (.primitive (.number (.ofNat f.size))),h) ∧
      Scheduled (methods call) h (request (.primitive p.value) []) (.typeError,h) 2 ∧
      (close o).own (indexKey f.size) = none

theorem push_iff : ClosedPush p f ↔ p.Test f := by
  constructor
  · rintro ⟨o,made,ready,ran⟩
    refine ⟨o,made,ready,?_⟩
    intro S s call
    obtain ⟨locked,length,ran,absent⟩ := ran s call
    exact ⟨prevent_iff.mp locked,read_iff.mp length,
      (scheduled_iff (modeled call) (by decide : 0 < 2)).mp ran,absent⟩
  · rintro ⟨o,made,ready,ran⟩
    refine ⟨o,made,ready,?_⟩
    intro S s call
    obtain ⟨locked,length,ran,absent⟩ := ran s call
    exact ⟨prevent_iff.mpr locked,read_iff.mpr length,
      (scheduled_iff (modeled call) (by decide : 0 < 2)).mpr ran,absent⟩

def All (p : Push) :=
  0 < p.factories.length ∧ p.present = .flag false ∧ Visits p.factories (ClosedPush p)

theorem all_iff : All p ↔ p.Passed := by
  have same := visits_iff (xs:=p.factories) (fun f => push_iff (p:=p) (f:=f))
  exact ⟨fun h => ⟨h.1,h.2.1,same.mp h.2.2⟩,
    fun h => ⟨h.nonempty,h.expected,same.mpr h.ran⟩⟩

theorem push_prefix {n : Nat} {o : Object} (ready : Ready o n) (idx : n < maxLength)
    (s : S) (call : Calls S) (v : Objects.Value) :
    let h := realm s (close o)
    ArrayIndexVM.Write call h 2 (indexKey n) v (.object 2) h.nodes.length (.normal false,h) ∧
    writeElement (close o) n true (indexKey n) v = (false,close o) ∧
    Trace (Flow.EditSchedule.walk (methods call) [.put 2 n v,.resize 2 (n+1)]) h
      ⟨.typeError,h,[.put 2 n v]⟩ h ∧
    ∀ rest, Trace (Flow.EditSchedule.walk (methods call) (.put 2 n v :: rest)) h
      ⟨.typeError,h,[.put 2 n v]⟩ h := by
  let h := realm s (close o)
  have failed := ready.failed (Nat.le_refl n) idx call s v
  have first : (pushOps call).put h 2 (indexKey n) v = some (.typeError,h) := by
    change (Objects.set call h 2 (indexKey n) v (.object 2) h.nodes.length).map Locked.reject = _
    rw [Objects.set_iff.mp failed]
    rfl
  have prefixRun : ∀ rest, Trace (Flow.EditSchedule.walk (methods call) (.put 2 n v :: rest)) h
      ⟨.typeError,h,[.put 2 n v]⟩ h :=
    fun _ => Flow.VM.execution_iff.mpr (Flow.EditSchedule.forward (modeled call) (.typeError first))
  exact ⟨ArrayIndexVM.write_iff.mpr failed,
    (ready.outside.refused (Nat.le_refl n) idx true {} v).2.2.2,prefixRun _,prefixRun⟩

theorem budget (ok : All p) (member : f ∈ p.factories) (s : S) (call : Calls S) (fuel : Nat) :
    ∃ o, Made f o ∧ Ready o f.size ∧
      let h := realm s (close o)
      Trace (Flow.EditSchedule.invoke (methods call) (request (.primitive p.value) []) fuel)
        h .typeError h ↔ 2 ≤ fuel := by
  obtain ⟨o,made,ready,works⟩ := ok.2.2.covers f member
  exact ⟨o,made,ready,Scheduled.limit (modeled call) (works s call).2.2.1 (by decide)⟩

end JsProof.JSCert.Registered.ArrayBoundaryVM
