import ObjectIntlOptionBoxInputs
import ObjectStringCreation
import Test262NumberTextWitness
import Test262Reflexivity

/-!
Template substitutions call String explicitly. A fresh Symbol with no
description formats normally through String, but not through new String.
The integer spelling is certified against Number::toString.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlOptionBox
open Values Objects


open Intl.OptionBox
open Intl.Filter (Memory State)
open Intl.Options (ascii)
open Strings.Creation

set_option exponentiation.threshold 4096

def codec : Strings.Codec where
  number n := if n = .ofNat 7 then some [55] else none
  big _ := none
  parse _ := none

def render : Strings.Ops State :=
  ⟨codec,⟨fun _ _ _ => none,fun _ _ => false,fun _ _ _ _ => none⟩,0,fun _ _ => none⟩

theorem exactNumbers {n s} (ok : codec.number n = some s) : NumberText.render n = some s := by
  unfold codec at ok
  dsimp only at ok
  split at ok
  · next eq =>
    cases eq
    cases ok
    exact NumberText.Witness.rendered (by kernel_rfl)
  · cases ok

abbrev Shown (id : SymbolId) (p : Specimen) (s : Text) :=
  ∀ h : Memory, Converted render h false (.supplied (p.value id) none) (.normal s,h)

def Roster := [Specimen.truth,.text,.seven,.symbol]

theorem shown (id : SymbolId) (p : Specimen) (mem : p ∈ Roster) : ∃ s, Shown id p s := by
  simp only [Roster,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact ⟨ascii "true",fun _ => convert_iff.mp rfl⟩
  · exact ⟨ascii "test",fun _ => convert_iff.mp rfl⟩
  · exact ⟨ascii "7",fun _ => convert_iff.mp rfl⟩
  · exact ⟨ascii "Symbol()",fun _ => convert_iff.mp rfl⟩

end JsProof.Test262.IntlOptionBox
