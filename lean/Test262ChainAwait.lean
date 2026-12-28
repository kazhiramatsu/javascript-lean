import Test262ChainAwaitRead

/-!
Both modes require the complete respective harness, all comparisons, exact completion arity, the FIFO history and a drained queue with no unhandled rejection. Neither grammar contains eval, with or a receiver sensitive to the strict call default.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ChainAwait
open GeneratorMeta (V flag num key ascii str)
open Objects (Heap Key Outcome Object ObjectId)
open Objects.Compound (chain Flow chain_iff)
open ValueChoice (nullish)
open Values (Datum Text Number)
open GeneratorMeta (unpack repack)
open Objects (Descriptor)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open ChainFlow (Ops Place Link Action load step perform run Runs run_iff)
open AsyncEdge (Op World Driver Execution Transition)

def parse (helper : Bool) (ts : Tokens) : Option Program := do
  let (p,[]) ← Read.script helper ts | none
  pure p

theorem parse_iff {helper ts p} :
    parse helper ts = some p ↔ Read.script helper ts = some (p,[]) := by
  constructor
  · intro ok
    obtain ⟨⟨_,tail⟩,read,ok⟩ := unpack ok
    cases tail with
    | nil => cases ok; exact read
    | cons => cases ok
  · exact fun read => repack read rfl

def Pass (helper caller : Bool) (src : String) :=
  ∃ ts p, LexedWith lex caller src ts ∧ parse helper ts = some p ∧ (driver p).Passes

theorem pass_both {raw header body : String} {helper ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse helper ts = some p)
    (ok : check p = true) (strict : Bool) : Pass helper strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,(check_iff p).mp ok⟩

theorem replay {helper caller src} (ok : Pass helper caller src) :
    ∃ ts p, LexedWith lex caller src ts ∧ parse helper ts = some p ∧ check p = true := by
  obtain ⟨ts,p,tokens,parsed,ok⟩ := ok
  exact ⟨ts,p,tokens,parsed,(check_iff p).mpr ok⟩

theorem Pass.observations {helper caller src} (ok : Pass helper caller src) :
    ∃ ts p s jobs t, LexedWith lex caller src ts ∧ Read.script helper ts = some (p,[]) ∧
      Execution (driver p) s jobs t ∧ p.post t.data ∧ t.tasks.unhandled = [] ∧
      t.tasks.queue = [] ∧ jobs.map mark = p.phases ∧
      ∀ budget, (driver p).run budget = some t ↔ p.phases.length ≤ budget := by
  obtain ⟨ts,p,tokens,parsed,s,jobs,t,ok⟩ := ok
  obtain ⟨post,empty,handled,phases,_⟩ := trace ok
  exact ⟨ts,p,s,jobs,t,tokens,parse_iff.mp parsed,ok,post,handled,empty,phases,exact_budget ok⟩

end JsProof.Test262.ChainAwait
