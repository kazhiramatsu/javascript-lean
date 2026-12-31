import Test262FunctionStaticNameAccess

/-! No class variable can escape its own group. Computed keys require the preceding lower-case conversion. The proof keeps different class and method allocations in disjoint local projections. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionStaticName
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open FunctionStorage (infoName)

inductive Command where
  | lower
  | group (definition : Definition) (checks : List Query)
  deriving Lean.ToExpr

abbrev Program := List Command

def execute : Program → Bool → List String → Option Unit
  | [],_,_ => some ()
  | .lower::rest,ready,names => do
    guard (!ready)
    execute rest true names
  | .group d qs::rest,ready,names => do
    guard (!names.contains d.binding)
    guard (!d.computed || ready)
    let h ← build d
    let _ ← inspect d h qs
    execute rest ready (d.binding::names)

inductive Runs : Program → Bool → List String → Prop where
  | nil : Runs [] active names
  | lower (conversion : Strings.Casing.Transformed .lower (ascii "NAME") (ascii "name"))
      (single : (!active) = true) (tail : Runs rest true names) :
      Runs (.lower::rest) active names
  | group {d : Definition} (fresh : (!names.contains d.binding) = true)
      (scope : (!d.computed || active) = true)
      (built : Built d h) (seen : ∀ q ∈ qs, Observed d h q)
      (tail : Runs rest active (d.binding::names)) :
      Runs (.group d qs::rest) active names

theorem runs {p active names u} (ok : execute p active names = some u) :
    Runs p active names := by
  induction p generalizing active names with
  | nil => exact .nil
  | cons c rest ih =>
    cases c with
    | lower =>
      obtain ⟨_,ok,r⟩ := Assign.bind_some_iff.mp ok
      exact .lower lowered (guarded ok) (ih r)
    | group d qs =>
      obtain ⟨_,fresh,r⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨_,scope,r⟩ := Assign.bind_some_iff.mp r
      obtain ⟨_,created,r⟩ := Assign.bind_some_iff.mp r
      obtain ⟨_,seen,r⟩ := Assign.bind_some_iff.mp r
      exact .group (guarded fresh) (guarded scope) (built created) (inspected seen) (ih r)

end JsProof.Test262.FunctionStaticName
