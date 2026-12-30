import ObjectIntlCaseCall
import Test262StringLocaleRealm
import Test262IntlLocaleCut
import Test262IntlNumeralLex

/-!
Each row contains a literal receiver, intrinsic member, a single
literal locale, string result and inert message. No source value is
obtained by replaying a native locale method.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCase
open Values Objects


open Strings.SpecialCase
open Strings.Casing (Direction)
open PromiseMethod (take Reader)
open IntlNumeral.Read (text)
open JsProof.Test262.Runtime (Lexeme)
abbrev Tokens := Runtime.Tokens
abbrev Words := List Lexeme

def next : IntlLocaleCut.Step := PromiseMethod.extra
def lexAll := IntlLocaleCut.lexAll next

structure Trial where
  input : Text
  direction : Direction
  locale : Language
  expected : Text
  deriving Repr, Lean.ToExpr

abbrev Program := List Trial

def languages : List Language := [.undetermined,.azeri,.turkish,.lithuanian]
def tag (s : Text) : Option Language := languages.find? fun l => decide (l.tag = s)

theorem tag_sound {s l} (ok : tag s = some l) : l.tag = s := by
  have found := List.find?_some ok
  exact of_decide_eq_true found

def sameValue : Words := [.word "assert",.dot,.word "sameValue",.lp]

def row : Reader Trial := fun ts => do
  let (input,t) ← text (← take sameValue ts)
  let ⟨.dot,_⟩::⟨.word method,_⟩::⟨.lp,_⟩::t := t | none
  let d ← StringLocale.direction method
  let (locale,t) ← text t
  let l ← tag locale
  let (expected,t) ← text (← take [.rp,.comma] t)
  let (_,t) ← text (← take [.comma] t)
  return (⟨input,d,l,expected⟩,← take [.rp,.semi] t)

def read : Nat → Tokens → Option Program
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (c,t) ← row ts
    return c::(← read n t)

def parse := read 64

end JsProof.Test262.IntlCase
