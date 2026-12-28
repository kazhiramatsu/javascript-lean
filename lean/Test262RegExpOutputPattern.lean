import Test262RegExpOutputMethod
import Test262RegExpSetObserve

/-! Read source text from constructor string values or a literal.
The former may already contain line terminator units from string
escapes. The latter remains subject to the literal token grammar. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpOutput
open Objects
open Values (Text)
open RegExpSteps (ops)

def alphabet (u : Nat) := decide (u = 10 ∨ u = 13 ∨ 32 ≤ u ∧ u < 127) &&
  ![91,92,93,123,125].contains u

def compile (s f : Text) : Option RegExpNames.Program := do
  guard (s.all alphabet && decide (s.length ≤ 512))
  guard (f = [] ∨ f = [103])
  let (body,n,[]) ← RegExpSyntax.expression false s.length .empty 0 (s.map Char.ofNat) | none
  guard (n = body.slots.length)
  return ⟨body,List.replicate n none,f.contains 103,false⟩

theorem numbered (ok : compile s f = some code) :
    code.names.length = code.body.slots.length ∧ code.unicode = false ∧
      code.global = f.contains 103 := by
  obtain ⟨_,_,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,_,rest⟩ := Assign.bind_some_iff.mp more
  obtain ⟨result,_,done⟩ := Assign.bind_some_iff.mp rest
  split at done
  next =>
    obtain ⟨_,allowed,final⟩ := Assign.bind_some_iff.mp done
    unfold guard at allowed
    split at allowed
    next eq =>
      cases final
      exact ⟨List.length_replicate.trans eq,rfl,rfl⟩
    next => cases allowed
  next => cases done

def language : RegExpSetSite.Language RegExpNames.Program where
  compile := compile
  accepts p := RegExpUnicode.allowed p.code
  run p := RegExpNames.run ops p
  Executed p := RegExpNames.Executed ops p
  checked := RegExpNames.run_iff

end JsProof.Test262.RegExpOutput
