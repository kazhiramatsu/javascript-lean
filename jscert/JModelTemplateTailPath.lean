import JModelTemplateTailStack
import Test262TemplateTailTrace

/-!
Count completed transfers, excluding the final zero branch. The ready
registry and the exact nonnegative numeric bound delimit the transfer
rule. No arbitrary path through an ill-formed context qualifies.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.TemplateTailPath
open Test262 Test262.TemplateTail
open AsyncMachine (Ends)
open TemplateTailStack (step schedule)
open IsolatedRead (trace)

inductive Move (p : TemplateTail.Program) : TemplateTail.Context → TemplateTail.Context → Prop where
  | tick (w ks a n) : Ready p w → n+1 ≤ limit →
      Ends (step p (current p w ks a (n+1))) () (.next (replace p ks n)) () →
      Move p (current p w ks a (n+1)) (replace p ks n)

variable {p : TemplateTail.Program} {c t : TemplateTail.Context} {n : Nat} {z : TemplateTail.Stop}

theorem movement : Move p c t ↔ Transfer p c t := by
  constructor
  · intro move
    cases move with
    | tick w ks a n ok safe ran =>
      rw [trace,TemplateTailStack.step_eq] at ran
      exact .proper w ks a n ok safe (selected ..) (reuse ok) (predecessor safe)
        (transfer p ks).2 (bounded p ks) ran
  · intro moved
    cases moved with
    | proper w ks a n ok safe _ _ _ _ _ ran =>
      exact .tick w ks a n ok safe (by rw [trace,TemplateTailStack.step_eq]; exact ran)

theorem continuation (move : Move p c t) :
    Preserves c t ∧ ∃ ks, c.stack = .f::ks ∧
      Ends (TemplateTailStack.schedule (stages p [.getTemplate,.subtract,.release]))
        c.stack () ks ∧ Within (ks.length+p.extra) (TemplateTail.schedule p) c.stack t.stack := by
  have done := movement.mp move
  obtain ⟨ks,start,ran,peak⟩ := done.bounded
  exact ⟨done.keeps,ks,start,by rw [Ends,Flow.Linear.store_trace,TemplateTailStack.performed]; exact ran,peak⟩

inductive Path (which : TemplateTail.Program) :
    TemplateTail.Context → Nat → TemplateTail.Stop → Prop where
  | stop {x out} : Ends (TemplateTailStack.step which x) () (.done out) () → Path which x 0 out
  | next {x y k out} :
      Move which x y → Path which y k out → Path which x (k+1) out

theorem reached : Path p c n z ↔ Completes p c n z := by
  constructor
  · intro ran
    induction ran with
    | stop done => rw [trace,TemplateTailStack.step_eq] at done; exact .terminal done
    | next first _ rest => exact .next (movement.mp first) rest
  · intro ran
    induction ran with
    | terminal done => exact .stop (by rw [trace,TemplateTailStack.step_eq]; exact done)
    | next first _ rest => exact .next (movement.mpr first) rest

end JsProof.JSCert.Registered.TemplateTailPath
