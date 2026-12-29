import Test262TypedDefineMachine

/-!
Key routing is done before any ordinary operation. The four decimal
spellings do not round-trip through ToNumber and Number::toString.
An arbitrary numeric-looking symbol description remains a Symbol.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedDefine
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot Classified Sample Prepared)
open TypedArraySetup (Request Built tracks factories)
open KeyedTable.Read (take word datum text Reader Atom)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding family same finish)
open TypedWindow (Environment)
open DescriptorScripts (Probe)

set_option exponentiation.threshold 4096

theorem known : refs.all (fun k => decide (TypedArrayIndex.route k = some .ordinary)) = true := by
  decide +kernel

theorem classified {k : Key} (ok : Slot k) : Classified k .ordinary := by
  rcases ok with rfl | rfl | rfl | rfl | found
  · exact TypedArrayIndex.classified_iff.mp rfl
  · exact TypedArrayIndex.classified_iff.mp rfl
  · exact .symbol
  · exact .symbol
  · exact TypedArrayIndex.classified_iff.mp
      (of_decide_eq_true ((checked_all _ _).mp known k found))

theorem not_index {k : Key} (ok : Slot k) : k.arrayIndex = none := by
  have rejected : refs.all (fun p => decide (p.arrayIndex = none)) = true := by decide +kernel
  rcases ok with rfl | rfl | rfl | rfl | found
  · rfl
  · rfl
  · rfl
  · rfl
  · exact of_decide_eq_true ((checked_all _ _).mp rejected k found)

theorem slot {q : Key} {s : Style} (ok : available s q) (n : Name) : Slot (n.ref q) := by
  cases n with
  | foo => exact .inl rfl
  | bar => exact .inr (.inl rfl)
  | first | indexLabel => exact .inr (.inr (.inl rfl))
  | second => exact .inr (.inr (.inr (.inl rfl)))
  | bound =>
    unfold available at ok
    split at ok
    · exact .inr (.inr (.inr (.inr ok)))
    · exact .inl ok

theorem nonnumeric {q : Key} {s : Style} (ok : available s q) (n : Name) :
    Classified (n.ref q) .ordinary ∧ (n.ref q).arrayIndex = none :=
  ⟨classified (slot ok n),not_index (slot ok n)⟩

theorem eligible {flags : Features} (env : Environment flags)
    {s : Style} {f : Factory} (inside : f ∈ selected s flags) :
    f ∈ factories .mutable flags ∧ (s.onlyFixed = true → tracks f = false) := by
  unfold selected at inside
  rw [TypedWindow.mutableOnly env] at inside
  split at inside
  · obtain ⟨used,fixed⟩ := List.mem_filter.mp inside
    exact ⟨used,fun _ => by simpa only [Bool.not_eq_true'] using fixed⟩
  · rename_i unrestricted
    exact ⟨inside,fun yes => False.elim (unrestricted yes)⟩

def validInput (k : Family) (zero : Bool) : Sample :=
  source k (if zero then .namedData else .basic)

theorem valid {k : Family} (family : k ≠ .all) (s : Style) :
    (source k s).check = true := by
  have shape : ∀ zero, (validInput k zero).check = true := by
    intro zero
    cases k <;> cases zero <;> first | exact False.elim (family rfl) | decide +kernel
  have eq : source k s = validInput k s.loop := by cases s <;> rfl
  rw [eq];exact shape _
end JsProof.Test262.TypedDefine
