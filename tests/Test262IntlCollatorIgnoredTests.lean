import Test262IntlCollatorIgnored

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.IntlCollatorIgnored.Tests
open Objects.Intl.Options (ascii)
open Objects.Intl.CollatorIgnored

def small (key x : String) : Program :=
  ⟨[ascii "4",ascii "2",ascii "4"],[(ascii key,[ascii x])]⟩

example : verify (small "co" "search") = true := rfl
example : verify (small "co" "standard") = true := rfl
example : verify (small "co" "phonebk") = false := rfl
example : verify (small "kf" "upper") = false := rfl
example : verify (small "kn" "true") = false := rfl
example : verify (small "kr" "zzzz-latn") = true := rfl
example : verify (small "kr" "zzzz-kn-true") = false := rfl
example : verify (small "ka" "xx") = false := rfl
example : verify (small "__proto__" "example") = false := rfl
example : verify ⟨[ascii "x"],[(ascii "ka",[ascii "abc"]),(ascii "ka",[ascii "abc"])]⟩ =
    false := rfl
example : Passed (small "ks" "level3") := verified rfl

example (k : Objects.ArraySort.Keyer) (x y z : List Objects.Value)
    (first : Objects.ArraySort.Ordered k x y)
    (again : Objects.ArraySort.Ordered k y z) : z = y := first.fixed again

end JsProof.Test262.IntlCollatorIgnored.Tests

#print axioms JsProof.Test262.IntlCollatorIgnored.passBoth
#print axioms JsProof.Test262.IntlCollatorIgnored.verified
