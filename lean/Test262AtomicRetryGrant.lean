import Test262AtomicRetrySlots

/-!
A drained pair emits each agent once and consumes exactly the affected list entries.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicRetry
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Format Span Bytes zeros residue)
open AtomicCell (Scalar Record Serial)
open AtomicAgent (View)
open AtomicImmediate (inspected)
open AtomicNotify (Effect Waiter Count)
open AsyncAtomicPair (Agent)
open AtomicWaitGate (Layout)

theorem granted (ok : p.grant m = some (x,q)) :
    (batch m p).removed = [held x] ∧
      log p ++ [.wake x.id] = log q ∧ ∀ y, after m p y = slot m q y := by
  cases p with
  | empty | done => cases ok
  | single y | pair y =>
    cases y <;> cases m <;> cases ok <;>
      exact ⟨rfl,rfl,by intro z; cases z <;> rfl⟩
  | sent y b =>
    cases b <;> cases y <;> cases m <;> cases ok <;>
      exact ⟨rfl,rfl,by intro z; cases z <;> rfl⟩

end JsProof.Test262.AtomicRetry
