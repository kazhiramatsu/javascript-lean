import Test262Constructors
import Test262MethodExtensions

/-! The 2026 additions are already part of the descriptor model.
Use precisely that table to check an isConstructor probe and a
direct new expression, without relying on the probe's expectation. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.MethodConstructors

abbrev Tokens := Constructors.Tokens
abbrev Program := List Constructors.Statement
abbrev lexAll := Arrow.lexAll

def library (root : String) : Properties.Table :=
  MethodExtensions.edition26.filter fun m => m.owner.head? == some root

def parse (ts : Tokens) : Option Program := do
  let p ← Constructors.parse ts
  let [.probe _ name _,.attempt attempt] := p | none
  guard (attempt.setup.isNone && attempt.arguments.isEmpty &&
    decide (name.names = attempt.target.names))
  return p

def check (p : Program) := Constructors.check library p
def Verified (p : Program) := Constructors.Completes library p

theorem verified {p} (ok : check p = true) : Verified p :=
  (Constructors.completes_iff library p).mp ok

private theorem bound {α β : Type} {x : Option α} {f : α → Option β} {y : β}
    (ok : x.bind f = some y) : ∃ v, x = some v ∧ f v = some y := by
  cases x with
  | none => cases ok
  | some v => exact ⟨v,rfl,ok⟩

theorem read {ts p} (ok : parse ts = some p) :
    Constructors.parse ts = some p ∧ p ≠ [] := by
  unfold parse at ok
  obtain ⟨ss,read,ok⟩ := bound ok
  cases ss with
  | nil => cases ok
  | cons first more =>
    cases first with
    | attempt => cases ok
    | probe =>
      cases more with
      | nil => cases ok
      | cons last tail =>
        cases last with
        | probe => cases ok
        | attempt =>
          cases tail with
          | cons => cases ok
          | nil =>
            obtain ⟨_,_,same⟩ := bound ok
            cases same
            exact ⟨read,by intro h;cases h⟩

end JsProof.Test262.MethodConstructors
