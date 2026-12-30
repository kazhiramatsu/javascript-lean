import ObjectIntlDurationLayout

/-!
The helper reads public resolvedOptions fields. Internal fractional styles have become numeric. The public view and the internal slots are decoded independently and the reads refer to real data descriptors.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Duration.Render
open Values (Number Text)
open Styles (Form Setting Slots Display)
open Options (ascii)
open Iteration.Proposal (integer)
namespace Helper

def asString (s : Styles.Slots) (name : String) : Option Text := do
  let some (.primitive (.text v)) := s.project name | none
  return v

def row (s : Styles.Slots) (k : Axis) : Option Setting := do
  let style ← Styles.choose Form.name (Styles.ordinary ++ [.numeric,.twoDigit]) (← asString s k.name)
  let display ← Styles.choose Display.name [.always,.auto] (← asString s (Styles.displayName k))
  return ⟨style,display⟩

def publicDigits (s : Styles.Slots) : Option (Option Nat) := do
  match s.project "fractionalDigits" with
  | none => return none
  | some (.primitive (.number n)) =>
    let i ← integer (.number n)
    guard (0 ≤ i ∧ i ≤ 9)
    return some i.toNat
  | _ => none

def table : List Axis :=
  [.years,.months,.weeks,.days,.hours,.minutes,.seconds,.milliseconds,.microseconds,.nanoseconds]

def read (s : Styles.Slots) : Option Styles.Slots := do
  let base ← Styles.choose Form.name [.short,.long,.narrow,.digital] (← asString s "style")
  let pairs ← table.mapM (fun k => do return (k,← row s k))
  return ⟨base,pairs,← publicDigits s⟩

def singular (k : Axis) := (ascii k.name).dropLast

theorem unitName (k : Axis) : singular k = ascii (Render.singular k) := by
  cases k <;> kernel_rfl

def names := "style" :: Styles.unitNames table

theorem readOnly (s : Styles.Slots) {h : Store} {i locale numbers}
    (root : h.node 0 = some {}) (node : h.node i = some (s.object locale numbers)) :
    ∀ k ∈ names, ResultField.Visible h i k (s.project k) := by
  have all : names.all Styles.unbound = true := by kernel_rfl
  exact fun k mem => Styles.observation ((Values.checked_all _ _).mp all k mem) root node

end Helper

end JsProof.Objects.Intl.Duration.Render
