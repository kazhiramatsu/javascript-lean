import Test262IntlInertKeys

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 3500000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlInertKeys.Tests
open Values Objects.Intl Objects.Intl.InertKeys
open Objects.Intl.Options (ascii)

def test (date : Bool) (tag : String) (entries : List (String × List String)) : Program :=
  ⟨[ascii tag],date,ascii (if date then "2001-01-01T02:03:00Z" else "9876543.21"),
    entries.map fun (k,xs) => (ascii k, xs.map ascii)⟩

example : verify false (test false "zh-Hant-TW"
    [("cu",["GBP"]),("nu",["finance","invalid"])]) = true := by kernel_rfl
example : verify true (test true "ja-JP" [("tz",["brsao"]),("nu",["traditio"])]) = true :=
  by kernel_rfl
example : verify true (test true "ja-JP" [("hc",["h11"])]) = false := by kernel_rfl
example : verify true (test true "ja-JP" [("ca",["japanese"])]) = false := by kernel_rfl
example : verify false (test false "ja-JP" [("nu",["arab"])]) = false := by kernel_rfl
example : verify false (test true "ja-JP" [("nu",["native"])]) = false := by kernel_rfl
example : verify true (test true "zh-Hans-CN" [("cu",["fi"])]) = false := by kernel_rfl
example : verify true (test true "ja-JP" [("tz",["gblon"]),("tz",["cator"])]) = false :=
  by kernel_rfl
example : verify false (test false "ja-JP" []) = false := by kernel_rfl
example : argument true (ascii "2000-02-30T01:00Z") = false := by kernel_rfl

example (d : Data) (x : Text) :
    Same true d ⟨ascii "tz",ascii "usnavajo"⟩ x :=
  same (by kernel_rfl) d (fun bad => by cases bad) true

example (d : Data) :
    Same false d ⟨ascii "nu",ascii "finance"⟩ (ascii "finance") :=
  same (by kernel_rfl) d (fun _ => rfl) false

example :
    (Numeral.resolve Numeral.standard ⟨ascii "ja-JP",some (ascii "arab"),none⟩).locale ≠
      (Numeral.resolve Numeral.standard ⟨ascii "ja-JP",none,none⟩).locale := by decide

def inputOK (s : String) := match lexAll s with
  | .error _ => false
  | .ok ts => (input ts).any (fun (z : (Bool × Text) × Tokens) => z.2.isEmpty && argument z.1.1 z.1.2)
example : inputOK "new Date(Date.parse('2024-10-12T17:10Z'));" = true := by kernel_rfl
example : inputOK "new Date(Date.parse('2024-10-12T17:10Z'), 1);" = false := by kernel_rfl
example : inputOK "17.5;" = true := by kernel_rfl
example : inputOK "17 .5;" = false := by kernel_rfl

end JsProof.Test262.IntlInertKeys.Tests

#print axioms JsProof.Test262.IntlInertKeys.passBoth
#print axioms JsProof.Test262.IntlInertKeys.verified
