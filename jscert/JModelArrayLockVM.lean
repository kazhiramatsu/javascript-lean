import JModelArrayIndexVM
import FlowObjectAssignment
import Test262ArrayLocked

/-!
PreventExtensions succeeds on the live array. Later attempts at an
absent index can fail in three different ways. An assignment can even
return its RHS despite the failed write. Conversion of descriptor fields
still precedes the Object and Reflect reports on rejected definitions.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayLockVM
open Objects
open Flow.Linear (Code fetch effect)
open ArrayLengthVM (Run run_iff fire dispatched)
variable {S A : Type} {h t : Heap S} {id n : Nat} {v : Objects.Value} {o : Object}

def prevent (id : ObjectId) : Code (Heap S) (Objects.Completion Bool) :=
  .read fun h => fetch (h.node id) fun o =>
    .write (h.setNode id (Integrity.close o)) (.done (.normal true))

theorem prevent_iff {out : Outcome S Bool} :
    Run (prevent id) h out ↔ Integrity.ordinary.prevent h id = some out := by
  rw [run_iff,prevent,effect,Integrity.ordinary]
  dsimp only
  cases h.node id <;> rfl

def assign (a : Assignment.Actions S A) :
    Code (Heap S) (Objects.Completion Objects.Value) :=
  Flow.ObjectEffect.store a fun hint => Flow.ObjectEffect.lift (fun h => a.rhs h hint)

theorem assign_iff {a : Assignment.Actions S A} {out : Outcome S Objects.Value} :
    Run (assign a) h out ↔ Assignment.Executes a h out := by
  obtain ⟨result,t⟩ := out
  rw [Run,Flow.VM.execution_iff]
  exact Flow.ObjectEffect.assignment_iff (fun _ => Flow.ObjectEffect.atomic _)

def define (m : Properties.Method) (hooks : Properties.Hooks S)
    (id : ObjectId) (k : Key) (attrs : Objects.Value) (fuel : Nat) :
    Code (Heap S) (Objects.Completion Objects.Value) :=
  Flow.DescriptorEffect.define m hooks (fire hooks.call) fuel (.object id) k attrs

theorem define_iff {m : Properties.Method} {hooks : Properties.Hooks S} {k : Key} {fuel : Nat}
    {out : Outcome S Objects.Value} :
    Run (define m hooks id k v fuel) h out ↔
      Properties.defineProperty m hooks h fuel (.object id) k v = some out := by
  rw [define,run_iff,Flow.Linear.effect_of_implements
    (Flow.DescriptorEffect.define_iff (dispatched hooks.call) _ _ _ _ _)]

def Blocked (o : Object) (n : Nat) (w : Bool) (k : Key) (d : Properties.Fields) :=
  ∀ next, ¬ Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (LengthRestore.chooseField n w k d) o) (Flow.VM.start (.done ()) next)

theorem blocked_iff {w : Bool} {k : Key} {d : Properties.Fields} :
    Blocked o n w k d ↔ Arrays.element o n w k d = none := by
  constructor
  · intro blocked
    cases eq : Arrays.element o n w k d with
    | none => rfl
    | some x =>
      exact False.elim
        (blocked x (LengthRestore.choose_iff.mpr (Arrays.element_iff.mp eq)))
  · intro stopped next installed
    have hit := Arrays.element_iff.mpr (LengthRestore.choose_iff.mp installed)
    rw [stopped] at hit
    cases hit

end JsProof.JSCert.Registered.ArrayLockVM
