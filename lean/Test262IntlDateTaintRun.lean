import ObjectIntlDateTaintNow
import Test262IntlTestStringRead

/-!
The original helper installs five setter variants per word. The default
constructor and the cached zero-argument formatter must both complete.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDateTaint
open Values (Text Number)
open Objects


open Intl.PrototypeTaint
open Intl.Options (field)
open PromiseMethod (take)
open IntlTestString.Read (literals)
abbrev Tokens := Runtime.Tokens
abbrev lexAll := PromiseMethod.lexAll
abbrev Program := List String

def bases : Program :=
  ["weekday","era","year","month","day","hour","minute","second","inDST"]

def parse (ts : Tokens) : Option Program := do
  let t ← take ([.word "taintProperties",.lp,.lb] ++ literals bases ++ [.rb,.rp,.semi]) ts
  let [] ← take [.word "var",.word "format",.eq,.word "new",.word "Intl",.dot,.word "DateTimeFormat",
    .lp,.rp,.semi,.word "var",.word "time",.eq,.word "format",.dot,.word "format",.lp,.rp,.semi]
    t | none
  return bases

def verify (ks : Program) := decide (ks = bases) && decide ((expanded ks).length = 45)

structure Passed (ks : Program) : Prop where
  selected : ks = bases
  count : (expanded ks).length = 45
  writes : Completed {} 3 (slots ks) (root ks)
  installed : ∀ name ∈ ks, ∃ j, (root ks).own (field name) = some (trap j)
  shadow : ∀ key v, DefinedOwn ks key v
  options : Intl.EmptyOptions.Clean .dateTime (child ks)
  entry : Intl.Ignored.Bound .date
  now : Intl.DateTaint.Format ks

theorem verified {p} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true] at ok
  exact ⟨of_decide_eq_true ok.1,of_decide_eq_true ok.2,installed _,
    fun _ hit => (installed _).inherited _ (original hit),definedOwn _,
    Intl.EmptyOptions.clean (by decide) _,Intl.Ignored.bound _,Intl.DateTaint.format _⟩
end JsProof.Test262.IntlDateTaint
