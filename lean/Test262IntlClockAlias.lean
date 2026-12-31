import Test262IntlClockAliasRead
import Test262Source

/-!
Bind the first failed assertion under the old projection and the
complete result under identifier preservation to both Script modes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlClockAlias
open Values (Text Number)
open Objects


open Intl.ClockAlias
open Intl.Options (ascii)
open Intl.NamedZone (Edition)

def pair : Program := ⟨india true,india false,0,0,india true,india false⟩
def verify (p : Program) := decide (p = pair)

structure Passed (p : Program) : Prop where
  given : p = pair
  calls : ∀ e old side, Instance e old side
  offset : Intl.DatePrimitive.millis localDay = 0+offset
  proposal : ∀ old render, result .identifier old render = .accepted
  legacy : ∀ render, result .primary true render = .fail 2 p.left p.required2
  modern : ∀ render, result .primary false render = .fail 1 p.right p.required

theorem verified {p} (ok : verify p = true) : Passed p := by
  rw [verify,decide_eq_true_eq] at ok
  subst p
  exact ⟨rfl,instanceOf,shifted,retained,oldPrimary,newPrimary⟩


def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (done : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified done⟩
end JsProof.Test262.IntlClockAlias
