import Test262GlobalPrimitiveRead

/-!
A pass is tied to the complete Script and an allowed execution mode. The strict alias write records a TypeError with the reserved value preserved. The one dynamic program has no source other than the exact initializer-free declaration.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.GlobalPrimitive
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey Store)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GlobalVisibility (take)

def Pass (m : Mode) (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs m strict p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved m p = true) (strict : Bool) (enabled : m.allows strict = true) :
    Pass m strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,(approved_iff enabled).mp ok⟩

theorem Pass.replay (ok : Pass m strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧
      m.allows strict = true ∧ approved m p = true := by
  obtain ⟨ts,p,source,read,run⟩ := ok
  exact ⟨ts,p,source,read,run.enabled,(approved_iff run.enabled).mpr run⟩

theorem Pass.strict_refusal (ok : Pass .strict true source) (call : Calls (Option Text)) :
    ∃ ts v t, LexedWith lex true source ts ∧ parse ts = some (.throughAlias v) ∧
      Committed .undef .global (.object 0) (declare .undef .global) t ∧
      Assign .undef t 0 true (num v) call (.typeError,t) ∧
      Get call t 0 Name.undef.key (.object 0) 1 (.normal .undef,t) := by
  obtain ⟨ts,p,spell,read,run⟩ := ok
  have allowed := run.classified
  obtain ⟨t,trace⟩ := run.execution call none
  cases p <;> try cases allowed
  exact ⟨ts,_,t,spell,read,trace⟩

theorem Pass.direct_value (ok : Pass .direct strict source) (call : Calls (Option Text)) :
    ∃ ts tag t, LexedWith lex strict source ts ∧
      parse ts = some (.evaluated tag (ascii "var x")) ∧
      EvalVar strict (ascii "var x") (.normal .undef,t) ∧ Fixed .undef t 0 := by
  obtain ⟨ts,p,spell,read,run⟩ := ok
  have yes := run.classified
  have chk := run.checks
  cases p <;> try cases yes
  obtain ⟨_,eq⟩ := chk
  rw [eq] at read
  exact ⟨ts,_,_,spell,read,eval_var strict,(direct_var strict call).1⟩

end JsProof.Test262.GlobalPrimitive
