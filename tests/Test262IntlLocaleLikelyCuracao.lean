import Test262IntlLocaleLikely

/-!
[CLDR 49 likelySubtags.xml](https://github.com/unicode-org/cldr/blob/release-49/common/supplemental/likelySubtags.xml)
lines 624 and 983. UTS #35 §4.3 removes likely subtags after adding
them. For this example, the very first minimization trial succeeds.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.IntlLocaleLikely.Curacao
open Objects.Intl.LocaleLikely
open Objects.Intl.LocaleDirection (Tag Maximal)

def source : Tag := ⟨"und",none,some "CW"⟩
def target : Tag := ⟨"pap",none,none⟩
def fullTag : Maximal := ⟨"pap","Latn","CW"⟩

theorem both (d : Table) (island : d source = some fullTag)
    (language : d target = some fullTag) :
    add d source = some fullTag ∧ add d target = some fullTag ∧
    Preference d fullTag (trials fullTag) target ∧
    maximize d source = fullTag.tag ∧ maximize d target = fullTag.tag ∧
    minimize d source = target ∧ minimize d target = target := by
  have first : add d source = some fullTag := by
    change ((probes source).findSome? d).map (fill source) = _
    rw [probes,List.findSome?_cons,island]; rfl
  have second : add d target = some fullTag := by
    change ((probes target).findSome? d).map (fill target) = _
    rw [probes,List.findSome?_cons,language]; rfl
  have cut : shrink d fullTag = target := by
    change ((target :: _).find? fun t => decide (add d t = some fullTag)).getD fullTag.tag = _
    rw [List.find?_cons,decide_eq_true second];rfl
  refine ⟨first,second,.hit second,?_,?_,?_,?_⟩
  · rw [maximize,first];rfl
  · rw [maximize,second];rfl
  · rw [minimize,first];exact cut
  · rw [minimize,second];exact cut

theorem cldr49 : minimize sample source = target :=
  (both sample (by kernel_rfl) (by kernel_rfl)).2.2.2.2.2.1

example : minimize sample source ≠ source := by rw [cldr49];decide
example : maximize sample source = maximize sample target := by kernel_rfl
example : ((comparisons .remove).take 15).length = 15 := by kernel_rfl
example : ((comparisons .remove).drop 15).head? =
    some (⟨.minimum,⟨source,""⟩,"pap"⟩,"") := by kernel_rfl

#print axioms JsProof.Test262.IntlLocaleLikely.Curacao.both
#print axioms JsProof.Test262.IntlLocaleLikely.Curacao.cldr49
end JsProof.Test262.IntlLocaleLikely.Curacao
