import Test262IntlPluralMembersRead
import Test262IntlPluralMembersCalls
import Test262Reflexivity

/-!
Bind the observed prototype, its extensibility and both borrowed methods to their entire Script.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlPluralMembers
open Values Objects


def verify : Program → Bool
  | .instanceTest => IntlConstruction.fresh .plural .omitted &&
      decide (process allocated (.object IntlConstruction.proto) = some (Intl.Options.ascii "[object Intl.PluralRules]"))
  | .functions => targets.all bad && Intl.ResultTable.allowed fields
  | .builtin => IntlConstruction.bound .plural frame
  | .unbranded => Method.select.site.admitted

def Passed (p : Program) := verify p = true ∧ match p with
  | .instanceTest => Allocated
  | .functions => Borrowed
  | .builtin => Builtins
  | .unbranded => Prototype

theorem verified {p} (ok : verify p = true) : Passed p := by
  refine ⟨ok,?_⟩
  cases p
  · exact allocatedOK
  · exact borrowed
  · exact standard
  · exact prototype


def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (done : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified done⟩
end JsProof.Test262.IntlPluralMembers
