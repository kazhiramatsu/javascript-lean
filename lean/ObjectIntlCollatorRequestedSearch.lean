import ObjectIntlCollatorRequested

/-!
String.prototype.indexOf reads all three probes at start zero.
A concrete index in the allowed default-locale fragment witnesses >= 0.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.CollatorRequested
open Values (Text Number Datum)
open Options (ascii)
open CollatorKeys

def index (s q : Text) : Datum := Strings.Search.answer s q .nan .indexOf
def minusOne : Datum := .number (.ofInt (-1))

structure Answers (s : Text) (i : Nat) : Prop where
  noFalse : index s (ascii "-kn-false") = minusOne
  noTrue : index s (ascii "-kn-true") = minusOne
  found : index s (ascii "-kn") = .number (.ofNat i)
  finite : i ≤ 18

theorem probes (b : Base) (phone : Bool) :
    Answers (rendered b phone) (b.tag.length + if phone then 13 else 2) := by
  cases phone <;> cases b <;> exact ⟨rfl,rfl,rfl,by decide⟩

structure Outcome (b : Base) (d : Data) (f : Preference.Features) (e : Extension) : Prop where
  tag : Language.parts (b.tag ++ e.suffix) = appended b e.fields
  active : Axis.kn.visible f = true
  read : ∀ h, Readback h f .kn (result b e d)
  numeric : (result b e d).value = .flag true
  answer : ∃ i, Answers (result b e d).locale i

theorem answers {b d f} (ok : Numeric d b) (visible : Preference.Features.numeric f = true)
    (e : Extension) : Outcome b d f e := by
  refine ⟨distinctKeys b e,visible,fun h => readback h _ _ _,?_,?_⟩
  · rw [selected ok]
  · rw [selected ok]
    exact ⟨_,probes b _⟩

end JsProof.Objects.Intl.CollatorRequested
