import Test262IntlDateGettersRead

/-!
ECMA-402 §11.1.2. Each read runs the accessor on the same receiver. A fallback
for an absent option cannot suppress any subsequent read.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDateGetters
open Values (Text Number)
open Objects


open Intl.Options Intl.Options.Order

def verify (p : Program) : Bool :=
  unique p.entries && (run .dateTime (hooks 0 p.entries) (names .dateTime)
    (initial p.entries)).any fun out =>
      match out.1 with
      | .normal _ => decide (out.2.extra.events = p.expected)
      | _ => false

def Passed (p : Program) : Prop :=
  unique p.entries = true ∧ ∃ h : Store,
    h.extra.events = p.expected ∧
    Trace .dateTime (hooks 0 p.entries) (names .dateTime) (initial p.entries) (.normal (),h) ∧
    ∀ key ∈ names .dateTime, ∃ a v b c,
      Get (getters p.entries) a 1 (field key) (.object 1) 2 (.normal v,b) ∧
      Converted .dateTime (hooks 0 p.entries).ops b key v c

theorem verified {p : Program} (yes : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true] at yes
  obtain ⟨u,yes⟩ := yes
  cases eq : run .dateTime (hooks 0 p.entries) (names .dateTime) (initial p.entries) with
  | none => rw [eq] at yes; cases yes
  | some o =>
    obtain ⟨x,h⟩ := o
    rw [eq] at yes
    cases x with
    | throwValue _ | typeError => cases yes
    | normal x =>
      have t := traced eq
      refine ⟨u,h,of_decide_eq_true yes,t,?_⟩
      intro k mem
      obtain ⟨a,v,b,c,r,d⟩ := t.covered k mem
      exact ⟨a,v,b,c,ordinary r,d⟩
end JsProof.Test262.IntlDateGetters
