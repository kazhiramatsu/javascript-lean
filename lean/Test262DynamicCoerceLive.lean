import Test262DynamicArgumentLoad
import ObjectExoticPrimitive

/-!
Resolve the two string keys through namespace [[Get]] and read their live bindings. Each module only declares and directly exports constant-result ordinary functions, with no imports or writes. Missing properties read as undefined. No thenable namespace can pass this gate.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicCoerce
open Values
open ModuleLive
open Objects.Assign (bind_some_iff)
open DynamicArgument (Namespace guard_ok host)

structure Slot where
  site : Location
  display : String
  result : Datum
  deriving Repr

def Slot.method (slot : Slot) : V :=
  .callable slot.site slot.display (.ordinary (.basic slot.result))

def value : Option Slot → V
  | some slot => slot.method
  | none => undef

def inspect (m : Namespace) (x : String) : Option (Option Slot) := do
  match ← m.read x with
  | .value (.scalar .undef) => some none
  | .value (.callable location label (.ordinary (.basic d))) => some (some ⟨location,label,d⟩)
  | _ => none

theorem inspected {m x slot} (h : inspect m x = some slot) :
    m.read x = some (.value (value slot)) := by
  unfold inspect at h
  obtain ⟨_,read,h⟩ := bind_some_iff.mp h
  split at h <;> cases h <;> exact read

def accepted (x : String) : Bool := x == "toString" || x == "valueOf"

def passive : Cmd → Bool
  | .declaration x (.definition display (.ordinary (.basic _)) true) =>
    accepted x && display == x
  | .publish x label => accepted x && x == label
  | .empty => true
  | _ => false

structure View where
  live : Namespace
  str : Option Slot
  val : Option Slot
  deriving Repr

def load (root : String) (file : Modules.File) : Option View := do
  guard ((host root file).valid file.name)
  let src ← Parse.one file
  guard (decide (src.name = file.name) && src.code.all passive)
  let slots ← complete [src] file.name
  let m : Namespace := ⟨src,slots⟩
  guard (decide (ModuleLive.lookup m.db file.name "then" = some .absent))
  guard (decide (ModuleLive.get slots ⟨file.name,namespaceKey⟩ = some (.value (.space file.name))))
  let a ← inspect m "toString"
  let b ← inspect m "valueOf"
  return ⟨m,a,b⟩

structure Loaded (root : String) (file : Modules.File) (v : View) : Prop where
  ready : (host root file).valid file.name = true
  source : Parse.one file = some v.live.src
  name : v.live.src.name = file.name
  closed : v.live.src.code.all passive = true
  linked : Modules.Links v.live.db file.name .ready
  evaluated : ∃ init order,
    instantiate v.live.db [v.live.src] = some init ∧
    Orders [v.live.src] [] [.visit file.name] order ∧
    exactOrder [v.live.src] order = true ∧ Runs v.live.db init order v.live.slots
  noThen : ModuleLive.lookup v.live.db file.name "then" = some .absent
  namespaceObject : ModuleLive.get v.live.slots ⟨file.name,namespaceKey⟩ =
    some (.value (.space file.name))
  strings : v.live.read "toString" = some (.value (value v.str))
  numbers : v.live.read "valueOf" = some (.value (value v.val))

theorem loaded {root file v} (ok : load root file = some v) : Loaded root file v := by
  unfold load at ok
  obtain ⟨_,ready,ok⟩ := bind_some_iff.mp ok
  obtain ⟨src,parsed,ok⟩ := bind_some_iff.mp ok
  obtain ⟨_,closed,ok⟩ := bind_some_iff.mp ok
  obtain ⟨_,step,ok⟩ := bind_some_iff.mp ok
  obtain ⟨_,noThen,ok⟩ := bind_some_iff.mp ok
  obtain ⟨_,ns,ok⟩ := bind_some_iff.mp ok
  obtain ⟨_,str,ok⟩ := bind_some_iff.mp ok
  obtain ⟨_,val,ok⟩ := bind_some_iff.mp ok
  cases ok
  have checks := guard_ok closed
  rw [Bool.and_eq_true] at checks
  unfold complete at step
  dsimp only at step
  cases status : Modules.link (database [src]) file.name with
  | none => rw [status] at step; cases step
  | some kind =>
    rw [status] at step
    cases kind with
    | invalid | missing | ambiguous => cases step
    | ready =>
      change (instantiate (database [src]) [src] >>= _) = _ at step
      obtain ⟨init,inst,step⟩ := bind_some_iff.mp step
      obtain ⟨order,planned,ran⟩ := bind_some_iff.mp step
      exact ⟨guard_ok ready,parsed,of_decide_eq_true checks.1,checks.2,Modules.link_sound status,
        ⟨init,order,inst,(plan_ok planned).1,(plan_ok planned).2,runs ran⟩,
        of_decide_eq_true (guard_ok noThen),of_decide_eq_true (guard_ok ns),inspected str,inspected val⟩

theorem Slot.executed (s : Slot) (m : Namespace) :
    invoke m.slots s.site (.ordinary (.basic s.result)) .apply =
      some (.value (.scalar s.result),m.slots) := rfl

end JsProof.Test262.DynamicCoerce
