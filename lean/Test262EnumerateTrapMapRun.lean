import ObjectOwnDescriptorEffects
import Test262EnumerateTraps
import Test262EnumerateTrapsClaims
import Test262Descriptor

/-! Nested proxy handler. Only ownKeys and getOwnPropertyDescriptor
are permitted on the outer proxy. The inner get checks existence and
returns each requested method. The log is produced by those calls. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.EnumerateTrapMap
open Objects Values
open EnumerateTraps (Messages Effects HeapState Installed realm realm_installed
  printed outer base denied)
open Objects.OwnDescriptors.Effects (Mapped)

structure Program where
  input : Test262.Enumerate.Input
  words : Messages
  expected : Text
  deriving Lean.ToExpr, Repr

def subject (p : Program) : Option Object := do
  let (.object i,h) ← p.input.eval Test262.Enumerate.initial | none
  guard (i == base && h.nodes.length == 2)
  h.node i

def objectPrototype : ObjectId := 10

def fresh (o : Object) : HeapState := ((realm true o).allocate {}).2

def bag (d : Descriptor) : Object :=
  {DescriptorScripts.attributes d with prototype := some objectPrototype}

def ops : Assign.Ops Effects :=
  {(EnumerateTraps.ops true).base with
    read := fun h _ _ => some (denied h)
    write := fun h _ _ _ => some (denied h)}

theorem starts (o : Object) :
    Installed true (fresh o) ∧ (fresh o).node base = some o ∧
    (fresh o).node objectPrototype = some {} :=
  ⟨⟨rfl,rfl⟩,rfl,rfl⟩

theorem method_order (o : Object) :
    ops.keys (fresh o) outer = Proxies.validate base
        (EnumerateTraps.returnNames (EnumerateTraps.record (fresh o)
          (.lookup (GeneratorMeta.key "ownKeys") (some EnumerateTraps.keysFn))) o)
          Proxies.honorsKeys :=
  (starts o).1.active_keys (starts o).2.1

def check (p : Program) : Bool := Id.run do
  let some o := subject p | return false
  let some (.normal _,h) := OwnDescriptors.Effects.run ops bag objectPrototype (fresh o) outer
    | return false
  return decide (printed p.words h.extra.reverse = some p.expected)

def Verified (p : Program) : Prop :=
  ∃ o i h, subject p = some o ∧ Installed true (fresh o) ∧
    Mapped ops bag objectPrototype (fresh o) outer (.normal i,h) ∧
    printed p.words h.extra.reverse = some p.expected

theorem verified {p} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases baseEq : subject p with
  | none => rw [baseEq] at ok; cases ok
  | some o =>
    rw [baseEq] at ok
    cases ran : OwnDescriptors.Effects.run ops bag objectPrototype (fresh o) outer with
    | none => simp only [Id.run,ran,pure] at ok; cases ok
    | some pair =>
      obtain ⟨result,h⟩ := pair
      simp only [Id.run,ran,pure] at ok
      cases result with
      | normal i => exact ⟨o,i,h,baseEq,(starts o).1,OwnDescriptors.Effects.run_iff.mp ran,of_decide_eq_true ok⟩
      | _ => cases ok

end JsProof.Test262.EnumerateTrapMap
