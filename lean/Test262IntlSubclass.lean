import ObjectIntlSubclassRendering
import ObjectIntlSubclassSegment
import Test262IntlSubclassRead

/-!
The two routes differ by the required compareArray include. Rendering
compares arbitrary stable service data, with the Locale tag proved
directly. No host-specific segmentation or punctuation is prescribed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSubclass
open Values Objects


open Intl.Subclass

def verify (helpers : Bool) (k : Program) := decide (helpers = decide (k = .segmenter))

def Checks : Program → Prop
  | .locale => Constructed .locale true ∧ ∀ data, Rendered data .locale true 8
  | .segmenter => SegmentComparison
  | .list => Formatted .list
  | .relative => Formatted .relative

def Passed (helpers : Bool) (k : Program) :=
  helpers = decide (k = .segmenter) ∧ Checks k

theorem verified {helpers k} (ok : verify helpers k = true) : Passed helpers k := by
  refine ⟨of_decide_eq_true ok,?_⟩
  cases k with
  | locale => exact ⟨constructed _ _,Intl.Subclass.locale⟩
  | segmenter => exact segmentComparison
  | list => exact formatted (by decide) (by decide)
  | relative => exact formatted (by decide) (by decide)


def Pass (helpers : Bool) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed helpers p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program} {helpers : Bool}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (yes : verify helpers p = true) (mode : Bool) : Pass helpers mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified yes⟩

end JsProof.Test262.IntlSubclass
