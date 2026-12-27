import Test262StringTrimRealm

/-! The checked answer follows one string conversion and two-sided
trimming. The assertion does not participate in either operation. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringTrim
open Objects
open Objects.Strings
open Values (Text)
open StringScripts (World)

def examine {S : Type} (ops : Ops S) (h : Heap S) (x : Objects.Value) (expected : Text) :
    Option (Heap S) := do
  let ⟨.normal (.text s),t,_⟩ ← (method.plan x []).run ops h | none
  guard (Harness.same (.text s) (.text expected))
  return t

def Trimmed {S : Type} (ops : Ops S) (h : Heap S) (x : Objects.Value)
    (expected : Text) (t : Heap S) :=
  nullish x = false ∧ ∃ s result,
    toText ops h x = some (.normal s,t) ∧ Text.Representable s ∧
    Executes ops h (method.plan x []) ⟨.normal (.text result),t,[.text x (.normal s)]⟩ ∧
    Trimming.Trims .both s result ∧ Harness.same (.text result) (.text expected) = true

theorem examined {S : Type} {ops : Ops S} {h t : Heap S} (ok : examine ops h x expected = some t) :
    Trimmed ops h x expected t := by
  obtain ⟨trace,run,rest⟩ := Assign.bind_some_iff.mp ok
  split at rest
  next s u es =>
    obtain ⟨coercible,raw,converted,valid,answer,events⟩ := Form.normal_iff.mp run
    cases events
    cases answer with
    | trim cut =>
      cases eq : Harness.same (.text s) (.text expected) <;> rw [eq] at rest <;> cases rest
      exact ⟨coercible,raw,s,converted,valid,run_iff.mp run,cut,eq⟩
  next => cases rest

def textOf (h : World) : Objects.Value → Option Objects.Value
  | .primitive (.text s) => some (.primitive (.text s))
  | .object i => StringScripts.unbox h 15 i
  | _ => none

def readback (h : World) (x : Objects.Value) : Option Text → Option World
  | none => some h
  | some expected => do
    let t ← locate toStringMethod h x
    let .primitive (.text s) ← textOf t x | none
    guard (Harness.same (.text s) (.text expected))
    return t

inductive Readback (h : World) (x : Objects.Value) : Option Text → World → Prop where
  | skip : Readback h x none h
  | same : StringMethodLoan.Resolved toStringMethod h x t →
      textOf t x = some (.primitive (.text s)) →
      Harness.same (.text s) (.text expected) = true → Readback h x (some expected) t

theorem read_back (ok : readback h x expected = some t) : Readback h x expected t := by
  cases expected with
  | none => cases ok; exact .skip
  | some expected =>
    obtain ⟨u,lookup,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨v,got,rest⟩ := Assign.bind_some_iff.mp rest
    split at rest
    next s =>
      cases eq : Harness.same (.text s) (.text expected) <;> rw [eq] at rest <;> cases rest
      exact .same (located lookup) got eq
    next => cases rest

end JsProof.Test262.StringTrim
