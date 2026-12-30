import Test262HarnessVerifyRead

/-!
Property verification with incomplete arguments, absent descriptors,
SameValue checks, wrong argument types and caught messages. Success of
a throws assertion needs an abrupt completion and a matching constructor.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.HarnessVerify
open Objects
open Values (Number Text Datum)
open GeneratorMeta (ascii key num str flag V unpack repack guarded)
open DescriptorScripts (Store normalObject)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open HarnessSelf (Read)
open HarnessProbe (asValue)
open HarnessArray (Decision)
open TryCatch (World)
open DescriptorScripts (readKey)

def Pass (strict : Bool) (source : String) : Prop :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Executed strict p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,sound ok strict⟩

theorem diagnostic_exact {strict s c text t} (ok : Step strict s ⟨c,.caught text⟩ t) :
    invoke s.1 c = some (.fail text,t.1) ∧ Caught strict text text t.2 := by
  obtain ⟨r,hit,test⟩ := ok
  cases r with
  | pass => cases test
  | fail msg =>
    obtain ⟨eq,got⟩ := test
    subst msg
    exact ⟨hit,got⟩

theorem omitted_rejected {strict s receiver name t}
    (ok : Step strict s ⟨.short receiver name,.success⟩ t) : False := by
  obtain ⟨r,hit,test⟩ := ok
  cases receiver
  all_goals
    rw [invoke] at hit
    obtain ⟨_,_,rest⟩ := unpack hit
    obtain ⟨_,_,eq⟩ := unpack rest
    have answer := congrArg Prod.fst (Option.some.inj eq)
    change Decision.fail [] = r at answer
    subst r
    cases test

end JsProof.Test262.HarnessVerify
