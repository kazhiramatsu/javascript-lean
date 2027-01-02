import FlowJumpGroupBody
import FlowTryForInWalk

/-!
The own-key cursor examines the fixed ordinary heap. Each emitted key
updates the script variable before increment and transfer. The halted
cursor and the observed seen need not enumerate every key.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.JumpGroupComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open TryFlowComposition (Block Implements follow)
open TryLoopComposition (Actions Models Execution pump pump_eq)
open Values (Number Text)
open JumpGroup (Atom Act Inner Numeric Job Form Command successor)
variable {x y : Work} {a b : Act} {ls : List String} {s t : World}
  {r : TryFlow.Result Atom} {n fuel : Nat} {target : String} {msg : Text}
  {c : Command} {p q : JumpGroup.Program}

open Objects.ForIn (start still)
open JumpGroup (heap keys)

def byKey (target : String) (msg : Text) (ls : List String) (key : Text) : Work :=
  .read fun s => .write {s with key := some key} (JumpRoute.adapt ls (increment target msg))

theorem byKey_eq (target msg ls key) :
    Implements (byKey target msg ls key) (JumpGroup.byKey target msg ls key) :=
  fun s => JumpRoute.adapt_eq (increment_eq target msg) ls {s with key := some key}

def traversal (target : String) (msg : Text) (ls : List String) :=
  TryForInComposition.walk heap (byKey target msg ls) 16 (Objects.ForIn.start 0) .undef

theorem ready : Objects.ForIn.run still 16 heap (Objects.ForIn.start 0) = some (keys,heap) := rfl

theorem visited {seen : List Text}
    (path : Trace (traversal target msg ls) s (seen,r) t) :
    TryForIn.Visit heap (JumpGroup.byKey target msg ls) (Objects.ForIn.start 0) .undef s ⟨seen,r,t⟩ ∧
    seen.Nodup ∧ ∃ tail, keys = seen ++ tail := by
  have walk := (TryForInComposition.walk_iff (byKey_eq target msg ls) ready).mp path
  exact ⟨walk,walk.distinct.1,walk.initial_segment JumpGroup.enumeration⟩

def keyLoop (target : String) (msg : Text) : Iteration := fun ls =>
  (traversal target msg ls).bind fun visited => .done visited.2

theorem keys_eq (target msg ls) :
    Implements (keyLoop target msg ls) (JumpGroup.keyLoop target msg ls) := by
  intro s
  rw [keyLoop,sequence,traversal,TryForInComposition.walk_eq (byKey_eq target msg ls) ready,
    JumpGroup.keyLoop]
  cases TryForIn.complete (JumpGroup.byKey target msg ls) keys .undef s with
  | none => rfl
  | some out => obtain ⟨_,_,_⟩ := out; rfl

end JsProof.Test262.JumpGroupComposition
