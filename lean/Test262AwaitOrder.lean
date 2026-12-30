import Test262AwaitOrderRead
import Test262AwaitOrderLaws

/-!
The proof consumes every lexical token and records an execution with exact budget, ordinary promise and thenable properties, assertion snapshot, final fulfillment states and one direct report.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AwaitOrder
open JsProof.Objects
open JsProof.Values (Datum Number Text)
open GeneratorMeta (V key num)
open Async (unitResult)
open AsyncEdge (World bind_some guard_true)
open AwaitReaction (numeric receiver resolve suspend dispatch)
open AwaitReaction.Deferred (Batch Driver Execution)

def Observed (_strict : Bool) (p : Program) :=
  approved p = true ∧ ∃ s jobs t, Ended p s jobs t

theorem evaluated {p : Program} (strict : Bool) (ok : approved p = true) : Observed strict p :=
  ⟨ok,approved_iff.mp ok⟩


def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Observed strict p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,evaluated strict ok⟩

theorem Pass.replay (ok : Pass strict src) :
    ∃ h b ts p, src = script strict (h ++ b) ∧ headerOK h = true ∧
    Destructuring.Scanned false (bytes b) ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,⟨h,b,join,head,scan⟩,parsed,run⟩ := ok
  exact ⟨h,b,ts,p,join,head,scanned scan,parsed,run.1⟩

theorem Pass.executes (ok : Pass strict src) :
    ∃ ts p s jobs t, LexedWith lex strict src ts ∧ parse ts = some p ∧
      Ended p s jobs t ∧ (∀ n, (driver p).run n = some t ↔ p.mode.events.length ≤ n) := by
  obtain ⟨ts,p,tokens,parsed,_,s,jobs,t,ended⟩ := ok
  exact ⟨ts,p,s,jobs,t,tokens,parsed,ended,ended.budget⟩

end JsProof.Test262.AwaitOrder
