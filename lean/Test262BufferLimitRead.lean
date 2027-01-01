import Test262BufferLimitEffects
import Test262GeneratorMetaSyntax

/-!
Recognize the two computations in order. An unexpected error class or a changed receiver family is rejected.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferLimit
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers
open JsProof.Objects.Buffers.Build


open JsProof.Test262.Runtime (Tokens)
open BufferSlots.Read (take finish)
open BufferBuild.Read (beginThrows kind)

abbrev lex := BufferBuild.lex

def expression (x : Amount) : Tokens → Option Tokens :=
  match x with
  | .seven => take [.number 7,.star,.number 1125899906842624]
  | .largest => take [.number 9007199254740992,.minus,.number 1]

def assertion (x : Amount) (ts : Tokens) : Option (Program × Tokens) := do
  let (.range,r) ← beginThrows ts | none
  let (s,r) ← kind (← take [.word "new"] r)
  let (option,r) ← match take [.number 0,.comma,.lc,.word "maxByteLength",.colon] r with
    | some a => do pure (true,← take [.rc] (← expression x a))
    | none => do pure (false,← expression x r)
  return (⟨s,option⟩,← finish (← take [.rp,.semi,.rc] r))

def parse (ts : Tokens) : Option Program := do
  let (a,r) ← assertion .seven ts
  let (b,[]) ← assertion .largest r | none
  guard (a.shared == b.shared && a.option == b.option)
  return a

theorem split {ts p} (ok : parse ts = some p) :
    ∃ r, assertion .seven ts = some (p,r) ∧ assertion .largest r = some (p,[]) := by
  rw [parse] at ok
  obtain ⟨⟨a,r⟩,first,ok⟩ := GeneratorMeta.unpack ok
  obtain ⟨⟨b,rest⟩,second,ok⟩ := GeneratorMeta.unpack ok
  cases rest with
  | cons => cases ok
  | nil =>
    change (guard (a.shared == b.shared && a.option == b.option) >>= fun _ => some a) = some p at ok
    obtain ⟨_,yes,done⟩ := GeneratorMeta.unpack ok
    obtain ⟨s,m⟩ := Bool.and_eq_true _ _ |>.mp (GeneratorMeta.guarded yes)
    have same : a = b := by
      obtain ⟨s₁,m₁⟩ := a
      obtain ⟨s₂,m₂⟩ := b
      have es : s₁ = s₂ := eq_of_beq s
      have em : m₁ = m₂ := eq_of_beq m
      cases es
      cases em
      rfl
    subst b
    have eq : some a = some p := done
    cases eq
    exact ⟨r,first,second⟩

end JsProof.Test262.BufferLimit
