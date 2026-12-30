import Test262IntlDateFraction

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 650000
namespace JsProof.Test262.IntlDateFraction.Checks
open Objects Values

def decode (s : String) : Option Program :=
  match lexAll s with
  | .ok t => parse t
  | .error _ => none


def checkScript (s : String) := (decode s).any verify


def config := "var dtf=new Intl.DateTimeFormat(undefined,{hour:'numeric'," ++
  "minute:'numeric',second:'numeric'});"

def short (x msg : String) := config ++ "var expected=dtf.format(0);" ++
  "assert.sameValue(dtf.format(" ++ x ++ "),expected,'format(" ++ msg ++ ")');"

def mapped (ret arrow : String) := config ++ "function formatAsString(dtf,time){return" ++ ret ++
  "dtf.formatToParts(time).map(part" ++ arrow ++ "=>part.value).join('');}" ++
  "var expected=formatAsString(dtf,0);assert.sameValue(formatAsString(dtf,-0.7)," ++
  "expected,'formatToParts(-0.7)');"

example : checkScript (short "-Number.MIN_VALUE" "-Number.MIN_VALUE") = true := by rfl
example : checkScript (short "+0" "+0") = true := by rfl
example : checkScript (short "1.1" "1.1") = false := by rfl
example : checkScript (short "-0.7" "0.7") = false := by rfl
example : checkScript (mapped " " "") = true := by rfl
example : checkScript (mapped "/**\n*/" "") = false := by rfl
example : checkScript (mapped " " "\n") = false := by rfl

example : (next false '`' (bytes "${message}: type for entry ${i}`")).isSome = true := by rfl
example : (next false '`' (bytes "${message}: type for entry ${i++}`")).isSome = false := by rfl
example : immediate [.lb] [⟨.lb,true⟩] = none := by rfl
example (d : Nat) (h : d < 10) (neg : Bool) :
    Dates.TimeClip.run (Term.tenth neg d).value = .finite 0 :=
  Intl.DateFraction.zero (tiny_decimal h (decimal neg d))

set_option exponentiation.threshold 4096 in
example : ¬Intl.DateFraction.Tiny (.ofNat 1) := by
  rw [←Intl.DateFraction.zero_iff]
  exact (by decide +kernel)

example : Intl.DateFraction.Zipped [] true := Intl.DateFraction.zipped (Nat.zero_le _) _

#print axioms JsProof.Test262.IntlDateFraction.passBoth
#print axioms JsProof.Objects.Intl.DateFraction.zero_iff
#print axioms JsProof.Objects.Intl.DateFraction.equal_run
#print axioms JsProof.Objects.Intl.DateFraction.noEarlyStop
#print axioms JsProof.Objects.Intl.DateFraction.zipped
#print axioms JsProof.Objects.Intl.DateFraction.combine
#print axioms JsProof.Test262.IntlDateFraction.tiny_decimal
end JsProof.Test262.IntlDateFraction.Checks
