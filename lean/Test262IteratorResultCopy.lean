import Test262IteratorRowsTicket
import Test262IteratorResultCopyRead

set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorResultCopy

open IteratorRows (Ticket)
open IteratorGuest (loop)

structure Checkpoints where
  context : Context
  ticket : Ticket
  deriving Lean.ToExpr

def propose (p : Program) : Option Checkpoints := do
  let (c,h) ← setup p
  let (q,_) ← IteratorRows.propose (run p.source c) (p.methods,h)
  return ⟨c,q⟩

theorem replay {p : Program} {q : Checkpoints}
    (initial : setup p = some (q.context,q.ticket.start.expand.2))
    (methods : q.ticket.start.pending = p.methods)
    (done : loop (run p.source q.context) q.ticket.start.pending q.ticket.start.expand.2 =
      some q.ticket.five.expand.2) : check p = true := by
  rw [methods] at done
  have e : execute p = some q.ticket.five.expand.2 := by
    rw [execute,initial]
    exact done
  rw [check,e]
  rfl

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified p

theorem pass {src header body : String} {ts : Runtime.Tokens} {p : Program}
    (joined : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (accepted : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll joined comment lex strict,parsed,verified accepted⟩

end JsProof.Test262.IteratorResultCopy
