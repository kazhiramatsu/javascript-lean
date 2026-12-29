import Test262IteratorGuestTicket
import Test262IteratorGuestLazyRead

set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorGuestLazy

open IteratorForeign (home)
open IteratorGuest (matrix Ticket loop)

def propose (p : Program) : Option Ticket := do
  let s ← matrix home p.rows
  let (c,_) ← IteratorGuest.propose (run p) s
  return c

theorem replay {p : Program} {c : Ticket}
    (prepared : matrix home p.rows = some c.start.expand)
    (run_all : loop (run p) c.start.pending c.start.expand.2 = some c.five.expand.2) :
    check p = true := by
  have result : execute p = some c.five.expand.2 := by
    rw [execute,prepared]
    exact run_all
  rw [check,result]
  rfl

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified p

theorem pass {src header body : String} {ts : Runtime.Tokens} {p : Program}
    (joined : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (accepted : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith lexAll joined comment lex strict,parsed,verified accepted⟩

end JsProof.Test262.IteratorGuestLazy
