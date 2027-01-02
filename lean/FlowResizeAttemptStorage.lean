import FlowResizeAttemptTyped
import FlowResizeAttemptOrdinary

/-! Resize operations share an actual byte store. A failed attempt
leaves it intact. The typed traversal reads that same store at the
appropriate phase on both byte orders. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeAttempts
open IteratorAttempt
open IteratorResizeCallback (Memory)
open Objects.ArrayCallback (Trail Invocation)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open Flow.Callback
open Flow.Linear (Code effect require require_iff)
open Flow (Runs)
variable {q : Request} {env : IteratorAttempt.Assignments} {z w : Trail Source}
  {u v : Trail TypedRABAttempt.State} {a b other shrunk : Bool}
open DataViewFlow (Trace)
open TypedResizeComposition (adjust adjust_iff)
open TypedSetStoreComposition (assertResult assert_iff)
open IteratorResizeCallback (concrete)
open TypedArrayResize (format)
variable {e : Element} {s t last : Block} {limit : Nat} {next : Request} {le : Bool}

def issue (q : Request) (e : Element) : Code Block Unit :=
  assertResult (adjust 0 (q.attempt.size * e.bytes) q.allowed) q.allowed

def Storage (q : Request) (e : Element) (limit : Nat) (s t : Block) :=
  Clear e limit q.size s ∧ Trace (issue q e) s () t ∧ Clear e limit q.after t

theorem storage_iff : Storage q e limit s t ↔ Physical q e limit s t := by
  rw [Storage,issue,assert_iff,adjust_iff]
  exact ⟨fun ⟨a,b,c⟩ => ⟨a,b,c⟩,fun old => ⟨old.initial,old.attempt,old.finalBlock⟩⟩

theorem caught (ran : Storage q e limit s t) (no : q.allowed = false) : t = s :=
  (storage_iff.mp ran).caught no

theorem consecutive (one : Storage q e limit s t) (two : Storage next e limit t last) :
    Trace ((issue q e).bind fun _ => issue next e) s () last := by
  exact Flow.VM.execution_iff.mpr (Runs.bind_iff.mpr
    ⟨(),t,Flow.VM.execution_iff.mp one.2.1,Flow.VM.execution_iff.mp two.2.1⟩)

def current (e : Element) (le : Bool) (s t : Block) : Typed.Read TypedRABAttempt.State :=
  fun h i => some ((concrete tracking e le (phase s t (TypedRABAttempt.project h)) i).getD .undef)

theorem supports (ran : Storage q e limit s t) (num : (format e).big = false) :
    Typed.Supports typed q (current e le s t) (TypedRABAttempt.machine q) := by
  refine ⟨?_,typed_eq q⟩
  intro h i _
  rw [current,(storage_iff.mp ran).read num]
  rfl

end JsProof.Test262.ResizeAttempts
