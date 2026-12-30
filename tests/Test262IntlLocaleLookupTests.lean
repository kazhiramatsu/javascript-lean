import Test262IntlLocaleLookup

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.IntlLocaleLookup.Tests
open Objects
open Intl.LocaleLookup
open Intl.Options (ascii)

example : Passed .fallback .longCo := verified (by kernel_rfl)
example : Passed .fallback .longNu := verified (by kernel_rfl)
example : Passed .fallback .root := verified (by kernel_rfl)
example : Passed .fallback .byFit := verified (by kernel_rfl)
example : Passed .fallback .byPrefix := verified (by kernel_rfl)
example : Passed .order .sorted := verified (by kernel_rfl)
example : Passed .resolve .supported := verified (by kernel_rfl)
example : verify .order .supported = false := by kernel_rfl
example : verify .resolve .sorted = false := by kernel_rfl
example : parse [] = none := by kernel_rfl
example : parse [.mk (.word "not_a_program") false] = none := by kernel_rfl
example : explicitCo.prefixes = [longName] := by kernel_rfl
example : (tag "zz" (some "BR") (.nu "latn") (some "Latn")).prefixes =
    ["zz-Latn-BR","zz-Latn","zz"] := by kernel_rfl
example : sample.nu explicitNu = [ascii "arab"] := by kernel_rfl
example : sample.co explicitCo .published = [ascii "phonebk"] := by kernel_rfl

def otherRow : Row where
  raw := [ascii "phonebk"]
  sorted := [ascii "phonebk"]
  permutation := .refl _
  ordered := .cons (fun _ h => by cases h) .nil
  small := by decide
  reserved := by intro x h; rw [List.mem_singleton] at h; rw [h]; decide

def different := {sample with table := fun _ => otherRow}
example : different.co long .published = [ascii "phonebk"] := by kernel_rfl
example : different.co long .draft = root := by kernel_rfl
example : different.co (tag "und") .published = root := by kernel_rfl
example : ¬ NeedsDefault different long := by
  intro h
  have bad := h (by decide)
  exact (show otherRow.sorted ≠ root by decide) bad

def missed := { sample with
  number := ⟨fun _ => true,fun _ => none⟩
  first := fun _ => ascii "thai" }
example : missed.number.filtered long .absent = [] := by kernel_rfl
example : missed.number.filtered long .lookup = [long.raw] := by kernel_rfl
example : missed.nu long = [ascii "thai"] := by kernel_rfl
example : resolve different (tag "de") (ascii "emoji") =
    some (output "de" (ascii "default")) := by kernel_rfl
example : resolve different (tag "de") (ascii "phonebk") =
    some (output "de" (ascii "phonebk")) := by kernel_rfl
example : resolve different (tag "de") (ascii "xy") = none := by kernel_rfl

end JsProof.Test262.IntlLocaleLookup.Tests

#print axioms JsProof.Test262.IntlLocaleLookup.passBoth
#print axioms JsProof.Test262.IntlLocaleLookup.verified
