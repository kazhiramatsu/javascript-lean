import Test262IntlSnapshotProbe
import Test262IntlSnapshotRead

/-!
Cache tests use no specific locale-data assumptions. Descriptor
tests use a successful en-US match, observed independently by the
host, and permit any numbering-system value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSnapshot
open Values Objects


def verify (helpers : Bool) (p : Program) := decide (p.properties = helpers)

def Passed (helpers : Bool) (p : Program) :=
  p.properties = helpers ∧ if p.properties then Probed p.family else Cached p.family

theorem verified {helpers p} (ok : verify helpers p = true) : Passed helpers p := by
  refine ⟨of_decide_eq_true ok,?_⟩
  split
  · exact probed _
  · exact cached _

def Pass (helpers : Bool) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed helpers p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program} {helpers : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (yes : verify helpers p = true) (mode : Bool) : Pass helpers mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified yes⟩

end JsProof.Test262.IntlSnapshot
