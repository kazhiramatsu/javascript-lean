import Test262IntlNumberSpan

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 3700000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlNumberSpan.Tests
open Objects.Intl.NumberSpan
open Objects.Intl.Options (ascii)

def num (s t : String) :=
  Pair.numbers ⟨false,ascii s⟩ ⟨false,ascii t⟩
def run (l : Site) (p : Plan) (v : Pair) (s : Values.Text) :=
  trial false l ⟨p,v,.text s⟩
def big := Pair.strings (ascii "101000000000000001") (ascii "101000000000000002")

example : run .us .decimal big
    (ascii "101,000,000,000,000,001" ++ [8211] ++ ascii "101,000,000,000,000,002") = true :=
  by kernel_rfl
example : run .us .decimal big (ascii "~101,000,000,000,000,000") = false := by kernel_rfl
example : run .portugal .whole (num "12" "36") (ascii "12 - 36" ++ [160,8364]) = true :=
  by kernel_rfl
example : run .portugal .signed (num "1.5" "3.7") (ascii "+1,50 - 3,70" ++ [160,8364]) = true :=
  by kernel_rfl
example : run .us .signed (num "1.5" "3.7") (ascii "+$1.50" ++ [8211] ++ ascii "3.70") = true :=
  by kernel_rfl
example : run .us .whole (num "4.51" "5.49") (ascii "~$5") = true := by kernel_rfl
example : run .us .whole (num "6.5" "6.5") (ascii "$7") = false := by kernel_rfl
example : run .us .whole (num "7" "8") (ascii "$7" ++ [32,8211,32] ++ ascii "$8") = true :=
  by kernel_rfl
example : (readText (ascii "123456789012345678901")).isSome = false := by kernel_rfl

def sameExpected (o : Origin) :=
  Call.mk .whole (num "6.5" "6.5")
    (.parts [⟨ascii "approximatelySign",[126],.shared⟩,
      ⟨ascii "currency",[36],o⟩,⟨ascii "integer",[55],.shared⟩])
example : trial true .us (sameExpected .shared) = true := by kernel_rfl
example : trial true .us (sameExpected .finish) = false := by kernel_rfl
example : Passed true ⟨.us,[sameExpected .shared]⟩ := verified (by kernel_rfl)

def gen (s : String) :=
  match lexAll s with
  | .error _ => false
  | .ok ts => (generator ts).isSome
example : gen "function * zip(a,b){assert.sameValue(a.length,b.length);for(let i=0;i<a.length;++i){yield [i,a[i],b[i]];}}" = true := by kernel_rfl
example : gen "function * zip(a,b){assert.sameValue(a.length,b.length);for(let i=0;i<a.length;++i){yield\n[i,a[i],b[i]];}}" = false := by kernel_rfl

def read (s : String) :=
  match lexAll s with
  | .error _ => false
  | .ok ts => match rangeCall .whole ts with
    | some (c,[]) => trial false .portugal c
    | _ => false
example : read "assert.sameValue(nf.formatRange(17, 32), '17 - 32\\u00a0€');" = true := by kernel_rfl
example : read "assert.sameValue(nf.formatRange(17, 32), '17 - 32 €');" = false := by kernel_rfl

end JsProof.Test262.IntlNumberSpan.Tests

#print axioms JsProof.Test262.IntlNumberSpan.passBoth
#print axioms JsProof.Test262.IntlNumberSpan.verified
