import Test262IntlDateConflictRead
import Test262NumberText
import Test262Reflexivity
import ObjectStringConversion

/-!
The diagnostic labels are produced by primitive additions or by interpolating the option key and value. Numeric substitutions are bounded to single digits and use Number::toString.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDateConflict
open Values Objects


open Intl.DateConflict
open Intl.Options (ascii)
set_option maxHeartbeats 1400000

def showValue : Input → Text
  | .string s => s
  | .number n => [48+n]

def label (computed : Bool) (x : Row) := if computed then
    ascii "new Intl.DateTimeFormat(\"en\", { " ++ ascii x.key.name ++ ascii ": \"" ++
    showValue x.value ++ ascii "\",  " ++ ascii x.style.name ++ ascii ": \"short\" }) throws TypeError"
  else ascii (x.style.name ++ "-" ++ x.key.name) ++ ascii ":"

def renderable : Input → Bool
  | .number n => decide (n = 1 ∨ n = 2 ∨ n = 3)
  | .string s => Strings.allowed s

def printable (computed : Bool) (x : Row) :=
  (if computed then renderable x.value else true) && Strings.allowed (label computed x)

def Rendered : Input → Prop
  | .number n => NumberText.render (.ofNat n) = some [48+n]
  | .string s => Text.Representable s

theorem render {x} (ok : renderable x = true) : Rendered x := by
  cases x with
  | string s => exact Strings.allowed_iff.mp ok
  | number n =>
    rw [renderable,decide_eq_true_eq] at ok
    rw [Rendered]
    rcases ok with rfl|rfl|rfl <;> kernel_rfl

structure Message (computed : Bool) (x : Row) : Prop where
  substitutions : computed = true → Rendered x.value
  complete : Text.Representable (label computed x)

theorem diagnostic {computed x} (ok : printable computed x = true) : Message computed x := by
  rw [printable,Bool.and_eq_true] at ok
  refine ⟨?_,Strings.allowed_iff.mp ok.2⟩
  intro yes
  rw [yes] at ok
  exact render ok.1
end JsProof.Test262.IntlDateConflict
