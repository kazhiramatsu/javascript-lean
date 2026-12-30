import Test262Reflexivity
import Test262IntlDurationStyles

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlDurationStyles.Checks
open Objects Values

open Intl.Duration.Styles (get resolve Form)
open Intl.Digits.Access (literal)
open JsProof.Test262.Runtime (Lexeme)

def tokens (xs : List Lexeme) : Tokens := xs.map (fun k => ⟨k,false⟩)
example : parse (tokens Read.defaults) = some .defaults := by kernel_rfl
example : parse (tokens Read.conflict) = some .conflict := by kernel_rfl
example : parse (tokens (Read.conflict ++ [.semi])) = none := by kernel_rfl
example : parse (tokens (Read.defaults.drop 1)) = none := by kernel_rfl
example : verify false .defaults = true := by kernel_rfl
example : verify false (.digits [some 3,some 8,none]) = true := by kernel_rfl
example : verify false (.digits [some 12]) = false := by kernel_rfl
example : verify true (.keys (Intl.Duration.Styles.labels Intl.Duration.Styles.ordered false)) = true := by kernel_rfl
example : verify false (.keys []) = false := rfl
example : verify true (.keys [Intl.Options.ascii "locale"]) = false := by kernel_rfl

example : get false .digital none .years none none = some ⟨.short,.auto⟩ := rfl
example : get false .narrow none .hours (some .numeric) none = some ⟨.numeric,.always⟩ := rfl
example : get true .narrow none .hours (some .numeric) none = some ⟨.twoDigit,.always⟩ := rfl
example : get false .long (some .twoDigit) .minutes none none = some ⟨.twoDigit,.always⟩ := rfl
example : get false .short (some .numeric) .milliseconds none none = some ⟨.fractional,.auto⟩ := rfl
example : get false .short (some .fractional) .nanoseconds (some .long) none = none := rfl
example : get false .long (some .fractional) .microseconds (some .numeric) (some .always) = none := rfl
example : get false .long (some .twoDigit) .seconds (some .short) none = none := rfl
example : get false .long (some .numeric) .minutes (some .numeric) (some .auto) =
    some ⟨.twoDigit,.auto⟩ := rfl

def badHours := literal [("hours",Intl.Duration.Styles.text "numeric"),("minutes",Intl.Duration.Styles.text "narrow")]
example : check badHours ⟨.numeric,.minutes,.narrow⟩ false = true := by kernel_rfl
example : check badHours ⟨.numeric,.seconds,.narrow⟩ false = false := by kernel_rfl
example : check badHours ⟨.twoDigit,.minutes,.narrow⟩ false = false := by kernel_rfl
example : parse (tokens [ .word "let",.word "invalidOptions",.eq,.lc,.rc,.semi]) = none := by kernel_rfl
example : title (bytes (conflictMessage .numeric)) = some (.word "#numeric",[]) := by kernel_rfl
example : title (bytes (defaultMessage .seconds)) = some (.word "#seconds",[]) := by kernel_rfl
example : title (bytes "${bad} test`") = none := by kernel_rfl
#print axioms JsProof.Test262.IntlDurationStyles.passBoth
end JsProof.Test262.IntlDurationStyles.Checks
