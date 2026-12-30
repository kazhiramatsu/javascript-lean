import ObjectIntlLocaleLikelyCall

/-!
The data read from the admitted literal tables. Each expectation is separate
from the CLDR projection and computed operations. Default fields follow the
source's left-to-right destructuring order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLocaleLikely
open Values Objects


open Intl.LocaleLikely
open Intl.Options (ascii)

structure Conversion where
  input : Input
  name : Option String := none
  largest : Option String := none
  shortest : Option String := none
  deriving DecidableEq, Repr, Lean.ToExpr

def Conversion.checks (r : Conversion) : List Check :=
  let ordinary := r.name.getD r.input.text
  [⟨.printed,r.input,ordinary⟩,
   ⟨.maximum,r.input,r.largest.getD ordinary⟩,
   ⟨.minimum,r.input,r.shortest.getD ordinary⟩]

def conversions : List Conversion := [
  ⟨⟨⟨"mo",none,none⟩,""⟩,some "ro",some "ro-Latn-RO",none⟩,
  ⟨⟨⟨"es",none,some "ES"⟩,"-preeuro"⟩,none,some "es-Latn-ES-preeuro",some "es-preeuro"⟩,
  ⟨⟨⟨"uz",none,some "UZ"⟩,"-cyrillic"⟩,none,some "uz-Latn-UZ-cyrillic",some "uz-cyrillic"⟩,
  ⟨⟨⟨"posix",none,none⟩,""⟩,none,none,none⟩,
  ⟨⟨⟨"hi",none,none⟩,"-direct"⟩,none,some "hi-Deva-IN-direct",none⟩,
  ⟨⟨⟨"zh",none,none⟩,"-pinyin"⟩,none,some "zh-Hans-CN-pinyin",none⟩,
  ⟨⟨⟨"zh",none,none⟩,"-stroke"⟩,none,some "zh-Hans-CN-stroke",none⟩,
  ⟨⟨⟨"aar",none,none⟩,"-x-private"⟩,some "aa-x-private",some "aa-Latn-ET-x-private",none⟩,
  ⟨⟨⟨"heb",none,none⟩,"-x-private"⟩,some "he-x-private",some "he-Hebr-IL-x-private",none⟩,
  ⟨⟨⟨"de",none,none⟩,"-u-kf"⟩,none,some "de-Latn-DE-u-kf",none⟩,
  ⟨⟨⟨"ces",none,none⟩,""⟩,some "cs",some "cs-Latn-CZ",none⟩,
  ⟨⟨⟨"hy",none,none⟩,"-arevela"⟩,some "hy",some "hy-Armn-AM",none⟩,
  ⟨⟨⟨"hy",none,none⟩,"-arevmda"⟩,some "hyw",some "hyw-Armn-AM",none⟩]

structure Pair where
  input : Input
  expected : Input
  deriving DecidableEq, Repr, Lean.ToExpr

def Pair.checks (op : Operation) (p : Pair) : List Check :=
  [⟨op,p.expected,p.expected.text⟩,⟨op,p.input,p.expected.text⟩]

def maximal : List Pair := [
  ⟨⟨⟨"en",none,none⟩,""⟩,⟨⟨"en",some "Latn",some "US"⟩,""⟩⟩,
  ⟨⟨⟨"en",some "Latn",none⟩,""⟩,⟨⟨"en",some "Latn",some "US"⟩,""⟩⟩,
  ⟨⟨⟨"en",some "Shaw",none⟩,""⟩,⟨⟨"en",some "Shaw",some "GB"⟩,""⟩⟩,
  ⟨⟨⟨"en",some "Arab",none⟩,""⟩,⟨⟨"en",some "Arab",some "US"⟩,""⟩⟩,
  ⟨⟨⟨"en",none,some "US"⟩,""⟩,⟨⟨"en",some "Latn",some "US"⟩,""⟩⟩,
  ⟨⟨⟨"en",none,some "GB"⟩,""⟩,⟨⟨"en",some "Latn",some "GB"⟩,""⟩⟩,
  ⟨⟨⟨"en",none,some "FR"⟩,""⟩,⟨⟨"en",some "Latn",some "FR"⟩,""⟩⟩,
  ⟨⟨⟨"it",some "Kana",some "CA"⟩,""⟩,⟨⟨"it",some "Kana",some "CA"⟩,""⟩⟩,
  ⟨⟨⟨"und",none,none⟩,""⟩,⟨⟨"en",some "Latn",some "US"⟩,""⟩⟩,
  ⟨⟨⟨"und",some "Thai",none⟩,""⟩,⟨⟨"th",some "Thai",some "TH"⟩,""⟩⟩,
  ⟨⟨⟨"und",none,some "419"⟩,""⟩,⟨⟨"es",some "Latn",some "419"⟩,""⟩⟩,
  ⟨⟨⟨"und",none,some "150"⟩,""⟩,⟨⟨"en",some "Latn",some "150"⟩,""⟩⟩,
  ⟨⟨⟨"und",none,some "AT"⟩,""⟩,⟨⟨"de",some "Latn",some "AT"⟩,""⟩⟩,
  ⟨⟨⟨"und",some "Cyrl",some "RO"⟩,""⟩,⟨⟨"bg",some "Cyrl",some "RO"⟩,""⟩⟩,
  ⟨⟨⟨"und",none,some "AQ"⟩,""⟩,⟨⟨"en",some "Latn",some "AQ"⟩,""⟩⟩]

def minimal : List Pair := [
  ⟨⟨⟨"en",none,none⟩,""⟩,⟨⟨"en",none,none⟩,""⟩⟩,
  ⟨⟨⟨"en",some "Latn",none⟩,""⟩,⟨⟨"en",none,none⟩,""⟩⟩,
  ⟨⟨⟨"ar",some "Arab",none⟩,""⟩,⟨⟨"ar",none,none⟩,""⟩⟩,
  ⟨⟨⟨"en",none,some "US"⟩,""⟩,⟨⟨"en",none,none⟩,""⟩⟩,
  ⟨⟨⟨"en",none,some "GB"⟩,""⟩,⟨⟨"en",none,some "GB"⟩,""⟩⟩,
  ⟨⟨⟨"en",some "Latn",some "US"⟩,""⟩,⟨⟨"en",none,none⟩,""⟩⟩,
  ⟨⟨⟨"en",some "Shaw",some "GB"⟩,""⟩,⟨⟨"en",some "Shaw",none⟩,""⟩⟩,
  ⟨⟨⟨"en",some "Arab",some "US"⟩,""⟩,⟨⟨"en",some "Arab",none⟩,""⟩⟩,
  ⟨⟨⟨"en",some "Latn",some "GB"⟩,""⟩,⟨⟨"en",none,some "GB"⟩,""⟩⟩,
  ⟨⟨⟨"en",some "Latn",some "FR"⟩,""⟩,⟨⟨"en",none,some "FR"⟩,""⟩⟩,
  ⟨⟨⟨"it",some "Kana",some "CA"⟩,""⟩,⟨⟨"it",some "Kana",some "CA"⟩,""⟩⟩,
  ⟨⟨⟨"th",some "Thai",some "TH"⟩,""⟩,⟨⟨"th",none,none⟩,""⟩⟩,
  ⟨⟨⟨"es",some "Latn",some "419"⟩,""⟩,⟨⟨"es",none,some "419"⟩,""⟩⟩,
  ⟨⟨⟨"ru",some "Cyrl",some "RU"⟩,""⟩,⟨⟨"ru",none,none⟩,""⟩⟩,
  ⟨⟨⟨"de",some "Latn",some "AT"⟩,""⟩,⟨⟨"de",none,some "AT"⟩,""⟩⟩,
  ⟨⟨⟨"bg",some "Cyrl",some "RO"⟩,""⟩,⟨⟨"bg",none,some "RO"⟩,""⟩⟩,
  ⟨⟨⟨"und",some "Latn",some "AQ"⟩,""⟩,⟨⟨"en",none,some "AQ"⟩,""⟩⟩]

def short : List Pair := [
  ⟨⟨⟨"und",none,none⟩,""⟩,⟨⟨"en",none,none⟩,""⟩⟩,
  ⟨⟨⟨"und",some "Thai",none⟩,""⟩,⟨⟨"th",none,none⟩,""⟩⟩,
  ⟨⟨⟨"und",none,some "419"⟩,""⟩,⟨⟨"es",none,some "419"⟩,""⟩⟩,
  ⟨⟨⟨"und",none,some "150"⟩,""⟩,⟨⟨"en",none,some "150"⟩,""⟩⟩,
  ⟨⟨⟨"und",none,some "AT"⟩,""⟩,⟨⟨"de",none,some "AT"⟩,""⟩⟩,
  ⟨⟨⟨"aae",some "Latn",some "IT"⟩,""⟩,⟨⟨"aae",none,none⟩,""⟩⟩,
  ⟨⟨⟨"aae",some "Thai",some "CO"⟩,""⟩,⟨⟨"aae",some "Thai",some "CO"⟩,""⟩⟩,
  ⟨⟨⟨"und",none,some "CW"⟩,""⟩,⟨⟨"pap",none,none⟩,""⟩⟩,
  ⟨⟨⟨"und",none,some "US"⟩,""⟩,⟨⟨"en",none,none⟩,""⟩⟩,
  ⟨⟨⟨"zh",some "Hant",none⟩,""⟩,⟨⟨"zh",none,some "TW"⟩,""⟩⟩,
  ⟨⟨⟨"zh",some "Hani",none⟩,""⟩,⟨⟨"zh",some "Hani",none⟩,""⟩⟩]

def extras := ["","-fonipa","-a-not-assigned","-u-attr","-u-co","-u-co-phonebk","-x-private"]

inductive Program where | convert | likely | remove
  deriving Repr, DecidableEq, Lean.ToExpr

def basis : Program → List Check
  | .convert => conversions.flatMap Conversion.checks
  | .likely => maximal.flatMap (Pair.checks .maximum) ++ minimal.flatMap (Pair.checks .minimum)
  | .remove => short.flatMap (Pair.checks .minimum)

def repetitions (op : Operation) (tails : List String) (p : Pair) :=
  let once : Check := ⟨op,p.expected,p.expected.text⟩
  let other : Check := ⟨op,p.input,p.expected.text⟩
  (once,"") :: tails.map fun s => (other,s)

def comparisons : Program → List (Check × String)
  | .convert => (basis .convert).map fun c => (c,"")
  | .likely => maximal.flatMap (repetitions .maximum extras) ++
               minimal.flatMap (repetitions .minimum extras)
  | .remove => short.flatMap (repetitions .minimum [""])

def privateOnly := ascii "x-private"

def verify (p : Program) :=
  (basis p).all Check.valid && (p != .likely || Intl.Locales.malformed privateOnly)
end JsProof.Test262.IntlLocaleLikely
