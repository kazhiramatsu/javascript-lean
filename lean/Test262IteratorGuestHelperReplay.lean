import Test262IteratorGuestHelperLoops

/-! No heap reset between the loops, no substitution of the function
values stored in the matrix, no simulated row accepted by trust. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorGuestHelper
open IteratorGuest (Ticket loop)

structure Checkpoints where
  first : Ticket
  second : Ticket
  deriving Lean.ToExpr

def propose (p : Program) : Option Checkpoints := do
  let (bs,h) ← setup p
  let (a,t) ← IteratorGuest.propose (trial p .next) (bs,h)
  let (b,_) ← IteratorGuest.propose (trial p .leave) (bs,t)
  return ⟨a,b⟩

theorem replay {p : Program} {c : Checkpoints}
    (start : setup p = some c.first.start.expand)
    (a : loop (trial p .next) c.first.start.pending c.first.start.expand.2 =
      some c.first.five.expand.2)
    (matrix : c.second.start.pending = c.first.start.pending)
    (continued : c.second.start.expand.2 = c.first.five.expand.2)
    (b : loop (trial p .leave) c.second.start.pending c.second.start.expand.2 =
      some c.second.five.expand.2) : check p = true := by
  rw [matrix,continued] at b
  have out : execute p = some c.second.five.expand.2 := by
    rw [execute,start]
    change ((loop (trial p .next) c.first.start.pending c.first.start.expand.2).bind
      (loop (trial p .leave) c.first.start.pending)) = _
    rw [a]
    exact b
  rw [check,out]
  rfl

end JsProof.Test262.IteratorGuestHelper
