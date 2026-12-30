import Test262IntlLegacyMatchRead
import ObjectIntlLegacyMatchSnapshot
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLegacyMatch.Tests
open Objects.Intl.LegacyMatch

def run (src : String) : Option (List Setup) := do
  let .ok ts := lexAll src | none
  let p ← parse ts
  guard (verify p)
  return p.calls

def callback (s : String) :=
  "testForUnwantedRegExpChanges(function(){/*same realm*/new Intl." ++ s ++ ";});"

def time (key : String) := "DateTimeFormat('de-DE-u-ca-gregory',{timeZone:'" ++ key ++ "'})"
def price (key : String) :=
  "NumberFormat('de-DE-u-nu-latn',{style:'currency',currency:'" ++ key ++ "'})"

example : run (callback (time "UTC") ++ callback (price "EUR")) =
    some [.utc,.euros] := by kernel_rfl
example : run (callback (time "EET")) = none := by kernel_rfl
example : run (callback (price "USD")) = none := by kernel_rfl
example : run (callback (price "EUR" ++ ";RegExp.input='x'")) = none := by kernel_rfl
example : run (callback ("Collator('de-DE-u-co-phonebk')") ++ "var RegExp;") = none :=
  by kernel_rfl
example : run "" = none := by kernel_rfl
example : labels.length = 20 := twenty
example : snapshot.own (key none) = some (.fresh .undef) := recorded none
example : (Objects.RegExpLegacyAccess.constructor none).own (key none) = none := by kernel_rfl
example : (reset (Objects.RegExpLegacyAccess.assign (initial ()) [97])).extra.slots
    (.field .input) = some [] := cleared _ _
example : Objects.RegExpLegacyAccess.read 0 (.field .input false) (.object 0)
    (Objects.RegExpLegacyAccess.assign (initial ()) [97]) =
    (.normal (.primitive (.text [97])),Objects.RegExpLegacyAccess.assign (initial ()) [97]) :=
  by kernel_rfl

end JsProof.Test262.IntlLegacyMatch.Tests

#print axioms JsProof.Test262.IntlLegacyMatch.passBoth
#print axioms JsProof.Test262.IntlLegacyMatch.verified
