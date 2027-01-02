import JModelArrayLiteralPrototype

/-! Declaration binds the completed array only after the parent commit.
Branch conditions compare strictly and assertions use SameValue. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayLiteralVM
open Objects Test262
open Flow (Runs)
open Flow.Linear (machine effect fetch sequence require require_iff)
open Flow.Linear.Gate (receiving)
open Flow.Linear.Query (Reads)
open Objects.Arrays (Factory Contents Slots)
open Test262.LiteralScripts (Realm V Expression Base Statement factory)
open Test262.SearchScripts.SearchFlow (Code)
variable {h t : Realm} {i : ObjectId} {es : Contents} {ys : Slots}

open Flow.Linear (insist runs_iff)
open Flow.Linear.Commands (receipt)
open Test262.ArrayScripts (declare)
open Test262.LiteralScripts (step)

theorem allocation (es h) : effect (create factory es) h = factory.create h es := by
  apply Option.ext
  rintro ⟨i,t⟩
  rw [← runs_iff,created,Arrays.create_iff]

def compare (a b : Expression) (pred : V → V → Bool) : Code Unit :=
  (expr a).bind fun x => (expr b).bind fun y => insist (pred x y) (.done ())

theorem comparison (a b pred h) :
    effect (compare a b pred) h = (LiteralScripts.compare h a b pred).map receipt := by
  rw [compare,LiteralScripts.compare]
  apply Flow.Linear.Gate.value (expr_effect a h)
  intro x t
  apply Flow.Linear.Gate.value (expr_effect b t)
  intro y u
  dsimp only
  cases pred x y <;> rfl

def command : Statement → Code Unit
  | .prototype k v => install k (.primitive v)
  | .declare name es => (create factory es).bind fun i =>
      .read fun t => .write (declare t name (.object i)) (.done ())
  | .bind name e => (expr e).bind fun v => .read fun t => .write (declare t name v) (.done ())
  | .same neg a b => compare a b (ArrayScripts.same neg)
  | .branch a b _ => compare a b ArrayScripts.strict

theorem command_effect (s h) : effect (command s) h = (step h s).map receipt := by
  cases s with
  | prototype => exact install_effect ..
  | same | branch => exact comparison ..
  | declare name es =>
    rw [command,step,sequence,allocation]
    cases factory.create h es <;> rfl
  | bind name e =>
    rw [command,step,sequence,expr_effect]
    cases e.eval h <;> rfl

theorem statement {s : Statement} :
    Runs machine (command s) h () t ↔ LiteralScripts.Performs h s t := by
  rw [runs_iff,command_effect,← LiteralScripts.step_iff]
  cases step h s <;> constructor <;> intro eq <;> cases eq <;> rfl

theorem declared {name : String} :
    Runs machine (command (.declare name es)) h () t ↔
      ∃ j u, Runs machine (create factory es) h j u ∧ t = declare u name (.object j) := by
  rw [statement,LiteralScripts.Performs]
  exact ⟨fun ⟨_,_,made,eq⟩ => ⟨_,_,created.mpr made,eq.symm⟩,
    fun ⟨_,_,ran,eq⟩ => ⟨_,_,created.mp ran,eq.symm⟩⟩

end JsProof.JSCert.Registered.ArrayLiteralVM
