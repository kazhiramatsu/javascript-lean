import ObjectLiteralReplaceExecution

/-! A symbolic input at the language length limit separates the two
unbounded-list projections. The replacement $& always restores the
string on the replaceAll path. The global empty regexp scan cannot
reach its terminating failure. No such string is allocated at runtime. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
namespace JsProof.Objects.LiteralReplace
open Values (Text Number)
open RegExpCore (Pattern Code Hit initial Scanned)
open Strings
open Strings.Occurrence (At)
open Strings.Replacement (First Matches next)

theorem representable_length (n : Nat) (le : n ≤ ArraySearch.limit) :
    ∃ s : Text, Text.Representable s ∧ s.length = n := by
  have size : (List.replicate n 0).length = n := List.length_replicate
  refine ⟨List.replicate n 0,⟨?_,Nat.le_trans (Nat.le_of_eq size) le⟩,size⟩
  clear size le
  induction n with
  | zero => intro u mem;cases mem
  | succ n ih =>
    intro u mem
    rw [List.replicate_succ] at mem
    cases mem with
    | head => decide
    | tail _ rest => exact ih u rest

theorem separates {s : Text} (extreme : s.length = ArraySearch.limit) :
    Replacement.Replaced .all s [] [36,38] s ∧
      ∀ hits, ¬ Visits s [] 0 hits :=
  ⟨Replacement.apply_iff.mp (Replacement.identity ..),
    fun _ => no_completion extreme (Nat.zero_le _)⟩

theorem counterexample :
    ∃ s : Text, Text.Representable s ∧ s.length = ArraySearch.limit ∧
      Replacement.Replaced .all s [] [36,38] s ∧
      ∀ hits, ¬ Visits s [] 0 hits := by
  obtain ⟨s,valid,extreme⟩ := representable_length _ (Nat.le_refl _)
  exact ⟨s,valid,extreme,separates extreme⟩

end JsProof.Objects.LiteralReplace
