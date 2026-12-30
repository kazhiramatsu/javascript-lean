import ObjectIntlLocaleCases
import ObjectIntlChoicePair
import Test262SymbolIdentity

/-!
testIntl.js getInvalidLocaleArguments. The helper promises a finite
dense table. The first sixteen outcomes do not depend on any locale
data. The proof quantifies over the value of the fractional Number.
Its rounding is immaterial to an element type check.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLocaleErrors
open Values Objects


open Intl.Locales (Input Error Fails)
open Intl.Options (ascii)
open Intl.Options.Choice (Pair pair)

structure Row where
  arg : Input
  expected : Error

def top (fraction : Number) : List Row :=
  [⟨.nullValue,.type⟩,
   ⟨.effect .length,.custom⟩,⟨.symbolLength,.type⟩,
   ⟨.effect (.lookup .hook),.custom⟩,⟨.effect (.method .hook),.custom⟩,
   ⟨.effect (.lookup .value),.custom⟩,⟨.effect (.method .value),.custom⟩,
   ⟨.effect (.lookup .text),.custom⟩,⟨.effect (.method .text),.custom⟩,
   ⟨.element (.primitive .undef),.type⟩,⟨.element (.primitive .null),.type⟩,
   ⟨.element (.primitive (.flag true)),.type⟩,
   ⟨.element (.symbol Symbols.Constant.toPrimitive.id),.type⟩,
   ⟨.element (.primitive (.number (.ofNat 1))),.type⟩,
   ⟨.element (.primitive (.number fraction)),.type⟩,
   ⟨.element (.primitive (.number .nan)),.type⟩]

def tags : List Text :=
  ["","i","x","u","419","u-nu-latn-cu-bob","hans-cmn-cn","abcdefghi","cmn-hans-cn-u-u",
   "cmn-hans-cn-t-u-ca-u","de-gregory-gregory","*","de-*"].map ascii ++
  [[20013,25991],[101,110,45,223],[305,100]]

def rows (fraction : Number) :=
  top fraction ++
    tags.map (fun t => Row.mk (.direct t) .range) ++
    tags.map (fun t => Row.mk (.singleton t) .range) ++
    tags.map (fun t => Row.mk (.second t) .range)

def check (r : Row) := r.arg.check r.expected

theorem checked (fraction : Number) : (rows fraction).all check = true := by rfl

def identities : Nat → List Row → List Objects.Value
  | _,[] => []
  | i,_::tail => .object i :: identities (i+1) tail

def expected : Error → Objects.Value
  | .type => .object 14
  | .range => .object 15
  | .custom => .object 2

structure Observed (r : Row) : Prop where
  destructured : ∀ sym, Pair sym r.arg.value (expected r.expected)
  failure : Fails r.arg r.expected

inductive Visit : Nat → List Row → List Objects.Value → Prop where
  | endOf : Visit i [] []
  | step : Observed r → Visit (i+1) rs rest → Visit i (r::rs) (.object i::rest)

theorem visit (i : Nat) {xs : List Row} (ok : xs.all check = true) :
    Visit i xs (identities i xs) := by
  induction xs generalizing i with
  | nil => exact .endOf
  | cons r rs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    exact .step ⟨fun _ => pair _ _ _,Input.checked ok.1⟩ (ih _ ok.2)

structure All (fraction : Number) : Prop where
  count : (rows fraction).length = 64
  symbol : Intl.Locales.Length.primitive = Symbols.Constant.toPrimitive.id
  iterated : ∀ sym, Intl.Options.Trials.Input sym (identities 32 (rows fraction))
  visited : Visit 32 (rows fraction) (identities 32 (rows fraction))

theorem allRows (fraction : Number) : All fraction :=
  ⟨rfl,rfl,fun sym => Intl.Options.Trials.materialized sym _
    (by change 64 ≤ Arrays.maxLength; decide),visit _ (checked fraction)⟩

end JsProof.Test262.IntlLocaleErrors
