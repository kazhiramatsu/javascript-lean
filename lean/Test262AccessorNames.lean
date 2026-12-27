import Test262CallbackBranch
import Test262GlobalNames
import Test262AccessorScan

/-! Keep the earlier conditional callback evaluator. The accessor reader
has the same closure and constructor conventions and a wider scope for
simple lexical names. It reserves the realm, harness, callbacks and Con. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.AccessorScripts
open Objects Values

abbrev lexAll := AccessorScan.lexAll
abbrev Tokens := SearchScripts.Parser.Tokens
abbrev Reader := SearchScripts.Parser.Reader

def localName (id : String) : Bool :=
  !CallbackScripts.callbackName id && id != "Con" && Realm.scriptIdentifier id

theorem unreserved {id : String} (ok : localName id = true) :
    Realm.scriptNames.contains id = false ∧ CallbackScripts.callbackName id = false ∧
    id ≠ "Con" := by
  rw [localName,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨⟨cb,ctor⟩,valid⟩ := ok
  refine ⟨Realm.not_global valid,?_,?_⟩
  · cases h : CallbackScripts.callbackName id with
    | false => rfl
    | true => rw [h] at cb; cases cb
  · intro eq
    rw [eq] at ctor
    cases ctor

theorem reserved {id : String} (known : Realm.scriptNames.contains id = true) :
    localName id = false := by
  cases ok : localName id with
  | false => rfl
  | true => rw [(unreserved ok).1] at known; cases known

namespace Parser

def term : Reader SearchScripts.Term
  | .word name :: xs => do
    if localName name then return (.name name,xs)
    SearchScripts.Parser.term (.word name :: xs)
  | xs => SearchScripts.Parser.term xs

def property : Reader SearchScripts.Property
  | .lb :: .word name :: .rb :: xs => do
    guard (localName name)
    return (.variableIndex name,xs)
  | xs => SearchScripts.Parser.property xs

def endAssertion : Tokens → Option Tokens
  | [.rp] | [.comma,.text _,.rp] => some []
  | .rp :: .semi :: more | .comma :: .text _ :: .rp :: .semi :: more => some more
  | _ => none

end Parser
end JsProof.Test262.AccessorScripts
