import Test262WrapperInheritance
import ObjectExoticPrimitive
import ObjectTag
import ObjectDelete
import Test262ObjectBoxLex

/-! The brand is determined by the receiver's private slot. Erasing
a writable method changes subsequent lookup but leaves the slot intact.
The two well-known symbols in this projection have distinct identities. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.WrapperTag
open Objects
open Values (Datum Text)
open BoxedBrand (World State)
open WrapperInheritance (Wrapper initial)
open PrimitiveHome (key)

def read (h : World) (i : ObjectId) (k : Key) (receiver : Objects.Value) :=
  Objects.get (fun _ _ _ h => (.typeError,h)) h i k receiver 3

def slots (h : World) (i : ObjectId) : Tagging.Slots :=
  match BoxedBrand.slot h.extra.slots i with
  | some (.number _) => {numberData := true}
  | some (.flag _) => {booleanData := true}
  | some (.text _) => {stringData := true}
  | _ => {}

def tags : Tagging.Operations State where
  realm := ⟨0,fun _ => none,fun s _ _ => s⟩
  brands := ⟨fun _ _ => false,fun _ _ => .ordinary⟩
  slots := slots
  get := read

def label (w : Wrapper) : Text := Assignments.ascii ("[object " ++ w.family.name ++ "]")

def Tagged (w : Wrapper) (h : World) (i : ObjectId) : Prop :=
  Tagging.Describes tags h (.object i) (.normal (.primitive (.text (label w))),h) ∧
    read h i Tagging.tagKey (.object i) = some (.normal .undef,h)

theorem object_method : BoxedBrand.Reads initial 0 "toString" 6 :=
  fun _ => get_iff.mpr rfl

theorem initial_tag (w : Wrapper) : Tagged w initial w.proto := by
  cases w <;> exact ⟨Tagging.sound rfl,rfl⟩

theorem kept_tag (w : Wrapper) (n : Option Nat) :
    Tagged w (WrapperInheritance.create initial w (w.input n)).2 w.proto := by
  cases w <;> exact ⟨Tagging.sound rfl,rfl⟩

theorem no_alias : Tagging.tagKey ≠ Key.symbol 1 := by decide

end JsProof.Test262.WrapperTag
