import JSourceForInputSource

/-! Entering the loop installs the actual argument. A false test restores the initial world. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open JsProof.Flow

variable {A : Type}
abbrev GuardInput.Stack (A : Type) := VM.Stack Flow.World Request Reply A Reply

def GuardInput.launch (jump : Bool) (args : List Val) :=
  let m := GuardInput.program jump
  VM.start (call m "spin" args) (Flow.Module.initial m)

def GuardInput.testing (jump : Bool) (args : List Val) (stack : GuardInput.Stack A) :=
  let m := GuardInput.program jump
  VM.Config.active (expand m (GuardInput.request jump)) (GuardInput.realm m args) stack

def GuardInput.resume (jump : Bool) (args : List Val) (stack : GuardInput.Stack A) (b : Bool) :=
  let m := GuardInput.program jump
  VM.Config.active (GuardInput.afterTest m jump b) (GuardInput.realm m args) stack

def GuardInput.finished (jump : Bool) : VM.Config Flow.World Request Reply Reply :=
  VM.start (.done (.ok .undef)) (Flow.Module.initial (GuardInput.program jump))

theorem GuardInput.reaches (jump : Bool) (args : List Val) :
    let e := expand (GuardInput.program jump)
    ∃ stack : GuardInput.Stack Reply,
      VM.Trace e (GuardInput.launch jump args) (GuardInput.testing jump args stack) ∧
      VM.Trace e (GuardInput.resume jump args stack false) (GuardInput.finished jump) := by
  intro e
  refine ⟨_,.next rfl (.next rfl (.next rfl (.next rfl .refl))),?_⟩
  exact .next rfl (.next rfl (.next rfl (.next rfl .refl)))

theorem GuardInput.test_step (jump : Bool) (args : List Val) (stack : GuardInput.Stack A) :
    VM.step (expand (GuardInput.program jump)) (GuardInput.testing jump args stack) =
      .more (GuardInput.resume jump args stack (truth (GuardInput.actual args))) :=
  GuardInput.advance jump args stack

theorem GuardInput.back (jump : Bool) (args : List Val) (stack : GuardInput.Stack A) :
    VM.Trace (expand (GuardInput.program jump)) (GuardInput.resume jump args stack true)
      (GuardInput.testing jump args (.push .done stack)) := by
  cases jump <;> exact .next rfl (.next rfl (.next rfl (.next rfl (.next rfl .refl))))

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.GuardInput.reaches
#print axioms JsProof.JSCert.Source.GuardInput.test_step
#print axioms JsProof.JSCert.Source.GuardInput.back
