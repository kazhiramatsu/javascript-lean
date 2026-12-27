import Test262ArgumentProbeRules
import Test262ArgumentProbeSlots

/-! A successful raw-source certificate supplies an execution
derivation for each invocation and every mode of the Script. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000

namespace JsProof.Test262.ArgumentProbes
open Objects DescriptorScripts

def Pass (helper strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith SearchScripts.lexAll strict effective ts ∧
    parseProgram ts = some p ∧ Completes strict helper p

theorem pass {src header body : String} {ts : Lex.Tokens} {p : Option Program}
    {m : Modes} {helper : Bool} (bind : src = header ++ body) (comment : headerOK header = true)
    (tokenized : SearchScripts.lexAll body = .ok ts) (parsed : parseProgram ts = p)
    (evaluated : p.any (check m helper) = true) (strict : Bool) (required : m.includes strict = true) :
    Pass helper strict (script strict src) := by
  cases p with
  | none => cases evaluated
  | some actual =>
    exact ⟨ts,actual,lexedWith SearchScripts.lexAll bind comment tokenized strict,parsed,
      (check_iff (p := actual) (m := m) (helper := helper)).mp evaluated strict required⟩

theorem Pass.invocations {helper strict : Bool} {effective : String}
    (ok : Pass helper strict effective) :
    ∃ ts p, LexedWith SearchScripts.lexAll strict effective ts ∧
      parseProgram ts = some p ∧ p.isEmpty = false ∧
      ∀ q, q ∈ p → Observed strict helper q := by
  obtain ⟨ts,p,raw,parsed,nonempty,checked⟩ := ok
  exact ⟨ts,p,raw,parsed,nonempty,fun _ mem => checked.every mem⟩

theorem strict_access_fails (vs : List V) :
    run true (activation true vs) (.read .callee) = some (.typeError,activation true vs) ∧
    run true (activation true vs) (.erase .callee) = some (.typeError,activation true vs) :=
  ⟨callee_strict vs,strict_delete vs⟩

theorem sloppy_access (vs : List V) :
    run false (activation false vs) (.read .callee) = some (.normal (.object fn),activation false vs) ∧
    run false (activation false vs) (.erase .callee) = some (.normal (boolean true),
      (activation false vs).setNode arg ((localObject false vs).erase ArgumentScripts.calleeKey)) :=
  ⟨callee_sloppy vs,sloppy_delete vs⟩

end JsProof.Test262.ArgumentProbes
