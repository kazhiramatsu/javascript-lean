import Test262SmStrictSlotsExecute

/-!
Only the helper's direct eval mode and the inner function affect these operations. The calling Script's mode cannot change a returned function's length or prototype descriptors.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictSlots
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open SmStrictBehavior (Row Request)
open Assign (lengthKey indexKey)

open SmStrictBehavior (Model Verified)
open SmStrictWrites (Store calls hooks props deletion pureExpr)

def approved (p : Program) := SmStrictBehavior.checkAll (model p.factory).probe p.requests

def Runs (p : Program) := Verified (model p.factory).Checked p.requests

theorem approved_iff {p} : approved p = true ↔ Runs p := Model.accepted

theorem Runs.every {p : Program} (ok : Runs p) {r} (row : r ∈ p.tests) :
    let request := RequestRow.expand p.factory r
    VerifiedRequest p.factory request.tight ∧ VerifiedRequest p.factory request.loose := by
  obtain ⟨_,_,seq,_⟩ := ok
  obtain ⟨a,b⟩ := seq.each (applied row)
  exact ⟨effects a,effects b⟩

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay {source : String} (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

end JsProof.Test262.SmStrictSlots
