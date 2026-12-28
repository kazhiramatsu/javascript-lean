import Test262ChainRejectionRead

/-! The host checkpoint is separate from the five assertions. A well-formed finding cannot be replayed as a conformance pass. -/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 21000
set_option maxHeartbeats 3800000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ChainRejection
open GeneratorMeta (V key num ascii str)
open Objects (Object ObjectId Heap)
open Values (Datum)
open AsyncEdge (Op Driver Transition)
open ChainAwait (Store)

def Diagnostic (caller : Bool) (src : String) :=
  ∃ ts p, LexedWith lex caller src ts ∧ Read.script ts = some (p,[]) ∧ Finding p

theorem diagnostic {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Diagnostic strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parse_iff.mp parsed,sound ok⟩

theorem no_clean_execution {caller src} (bad : Diagnostic caller src) :
    ∃ ts p, LexedWith lex caller src ts ∧ parse ts = some p ∧
      ∀ fuel, (driver p).check fuel = false := by
  obtain ⟨ts,p,tokens,read,_,_,_,_,_,_,_,_,_,_,_,_,_,never⟩ := bad
  refine ⟨ts,p,tokens,parse_iff.mpr read,?_⟩
  intro fuel
  cases e : (driver p).check fuel with
  | true => exact False.elim (never (AsyncEdge.Driver.checked e))
  | false => rfl

end JsProof.Test262.ChainRejection
