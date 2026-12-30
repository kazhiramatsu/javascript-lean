import Test262HarnessArrayRead

/-!
Link source replay to the heap trace. Every direct pass implies
corresponding values at all indices, and a throws assertion requires a
real failure and a matching constructor in the same realm.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.HarnessArray
open Objects Values
open Objects.Assign (indexKey lengthKey)
open GeneratorMeta (ascii key num str flag V unpack repack guarded)
open TryCatch (World)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

def Pass (strict : Bool) (source : String) : Prop :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧
    p.any Command.observes = true ∧ ∃ t, Executes strict {} p t

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,verified_run ok strict⟩

theorem all_observed {strict s p t}
    (step : Step strict s (.assertion p .returns) t) :
    ∃ a b u v r q, input s p.actual = some (a,u) ∧ input u p.expected = some (b,v) ∧
      a = .ref r ∧ b = .ref q ∧
      r.count = q.count ∧ (∀ i, i < r.count → sameAt v.heap r q i) := by
  have ok := assertion_pass step
  unfold compare at ok
  obtain ⟨⟨a,u⟩,first,rest⟩ := unpack ok
  obtain ⟨⟨b,v⟩,second,done⟩ := unpack rest
  obtain ⟨decision,hit,eq⟩ := unpack done
  have yes : decision = .pass := congrArg Prod.fst (Option.some.inj eq)
  rw [yes] at hit
  obtain ⟨r,q,x,y,len,cells,_⟩ := passed hit
  exact ⟨a,b,u,v,r,q,first,second,x,y,len,cells⟩

theorem failure_must_throw {strict s p t}
    (step : Step strict s (.assertion p .raises) t) :
    ∃ msg u, compare s p = some (.fail msg,u) ∧
      Observed strict u.heap t.heap .raises (.fail msg) := by
  cases step with
  | @checked _ answer u h _ evaluated seen =>
    cases answer with
    | pass => cases seen
    | fail msg => exact ⟨msg,u,evaluated,seen⟩

end JsProof.Test262.HarnessArray
