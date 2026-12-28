import Test262LabelValueSyntax

/-!
LabelIdentifier uses the decoded spelling. Distinguish script and module goals and the two enclosing grammar parameters. The same rejection applies to both escaped and unescaped forms.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LabelValue
open Negative.Names

inductive Family where
  | awaiting
  | yielding

def Family.name : Family → String
  | .awaiting => "await"
  | .yielding => "yield"

/-- A module always has strict mode code. Await and Yield refer to the
grammar parameters at the label, independently of the goal. -/
structure Context where
  strict : Bool
  isModule : Bool := false
  awaitParam : Bool := false
  yieldParam : Bool := false

def Program.requirement (p : Program) : Requirement := ⟨.label,⟨p.name,p.escaped⟩⟩

def Allowed (c : Context) (p : Program) : Prop :=
  Permitted (c.strict || c.isModule) p.requirement ∧
  (p.name = "await" → c.isModule = false ∧ c.awaitParam = false) ∧
  (p.name = "yield" → c.yieldParam = false)

theorem spelling (a b : Bool) (name : String) (n : Nat) (c : Context) :
    Allowed c ⟨name,a,n⟩ ↔ Allowed c ⟨name,b,n⟩ := by
  constructor <;> intro h <;> exact ⟨⟨h.1.ordinary,h.1.contextual,h.1.writable⟩,h.2⟩

theorem script_await (strict e : Bool) (n : Nat) :
    Allowed {strict} ⟨"await",e,n⟩ := by
  refine ⟨⟨rfl,fun _ => rfl,fun _ wrote => by cases wrote⟩,fun _ => ⟨rfl,rfl⟩,?_⟩
  exact fun _ => rfl

theorem script_yield (strict e : Bool) (n : Nat) :
    Allowed {strict} ⟨"yield",e,n⟩ ↔ strict = false := by
  cases strict with
  | false => exact ⟨fun _ => rfl,fun _ =>
      ⟨⟨rfl,(fun h => by cases h),(fun h => by cases h)⟩,fun _ => ⟨rfl,rfl⟩,fun _ => rfl⟩⟩
  | true =>
    constructor
    · intro ok
      cases (show true = false from ok.1.contextual rfl)
    · intro h;cases h

theorem no_module {p : Program} {c : Context} (moduleCode : c.isModule = true)
    (name : p.name = "await" ∨ p.name = "yield") : ¬Allowed c p := by
  intro ok
  rcases name with a | y
  · have h := (ok.2.1 a).1
    rw [moduleCode] at h
    cases h
  · have h := ok.1.contextual (by rw [moduleCode,Bool.or_true])
    change strictWord p.name = false at h
    rw [y] at h
    cases h

theorem no_parameter {p : Program} {c : Context}
    (reserved : (p.name = "await" ∧ c.awaitParam = true) ∨
      (p.name = "yield" ∧ c.yieldParam = true)) : ¬Allowed c p := by
  intro ok
  rcases reserved with ⟨a,hit⟩ | ⟨y,hit⟩
  · have h := (ok.2.1 a).2
    rw [hit] at h
    cases h
  · have h := ok.2.2 y
    rw [hit] at h
    cases h

end JsProof.Test262.LabelValue
