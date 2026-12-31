import Test262IntlNumberLimitsRun
import Test262Source
import Test262Reflexivity

/-!
This certificate is a diagnostic. It derives a necessary and
sufficient condition for all twelve comparisons in an implementation
with BigInt, including two opposite allowed choices that cause failure.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlNumberLimits
open Values Objects


open Intl.NumberLimits

structure Passed (p : Program) : Prop where
  values : Decoded p
  bound : Cutoff
  same : ∀ b, option Side.below.value b = option Side.boundary.value b
  straddles : ∀ s : Side, option s.value false < midpoint ∧ midpoint < option s.value true
  constrained : ∀ policy r s,
    ∃ v, p.convert policy r s = some v ∧ Converted r s (policy r s) v
  diagnostic : ∀ d, Distinct d → Conditional p d

theorem verified {p} (ok : verify p = true) : Passed p := by
  have found := decoded ok
  exact ⟨found,cutoff,same_options,brackets,
    fun policy r s => ⟨_,translates found policy r s,converted policy r s⟩,
    fun _ => conditional found⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ header body ts p, effective = script strict (header ++ body) ∧ headerOK header = true ∧
    lexAll body = .ok ts ∧ Scanned false (bytes body) ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (done : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨_,_,_,_,congrArg (script mode) bind,comment,lex,readToEnd lex,read,verified done⟩
end JsProof.Test262.IntlNumberLimits
