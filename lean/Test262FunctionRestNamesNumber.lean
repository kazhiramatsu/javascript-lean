import Test262FunctionRestNamesNames

/-! A small conversion cache with each entry justified by NumberText.render. The generic conversion remains available outside the cache. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionRestNames
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open JsProof.Test262.Negative
open Negative.Bindings (Parameter Definition)
open GeneratorMeta (unpack)
open JsProof.Test262.Runtime (Lexeme Tokens)

def decimal := FunctionComputedName.decimal

theorem forty_two : NumberText.render (.ofNat 42) = some (decimal 42) := by rfl'

def fast (n : Values.Number) : Nat → Option Nat
  | 0 => none
  | k+1 => if n = .ofNat k then some k else fast n k

theorem recognized {n ks k} (ok : fast n ks = some k) :
    n = .ofNat k ∧ k < ks := by
  induction ks with
  | zero => cases ok
  | succ x ih =>
    rw [fast] at ok
    split at ok
    · rename_i match_
      cases ok
      exact ⟨match_,Nat.lt_succ_self _⟩
    · obtain ⟨hit,small⟩ := ih ok
      exact ⟨hit,Nat.lt_succ_of_lt small⟩

def render (n : Values.Number) :=
  if n = .ofNat 42 then some (decimal 42)
  else match fast n 16 with
    | some k => some (decimal k)
    | none => NumberText.render n

theorem rendered (n) : render n = NumberText.render n := by
  unfold render
  split
  · rename_i hit
    rw [hit,forty_two]
  · cases hit : fast n 16 with
    | none => rfl
    | some k =>
      obtain ⟨match_,ok⟩ := recognized hit
      rw [match_,FunctionComputedName.decimal_small k ok]
      rfl

end JsProof.Test262.FunctionRestNames
