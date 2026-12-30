import Test262IntlLegacyConstructor
import ObjectCreate

/-!
The Object.create receiver has the correct parent but no Intl slot.
Without legacy mode the receiver itself fails the final brand check.
With legacy mode the missing fallback value fails instead. This is
independent of the body of the method or accessor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLegacy
open Values Objects


open Intl.Legacy (Family)
open IntlConstruction (ctor proto)
open ConstructorRealm (instanceObject)
open GeneratorMeta (Store key)

inductive Member where
  | format
  | options
  deriving Repr, Lean.ToExpr, DecidableEq

def Member.name : Member → String
  | .format => "format"
  | .options => "resolvedOptions"
def Member.property : Member → Descriptor
  | .format => .accessor (some formatId) none false true
  | .options => .data (.object resolvedId) true false true

def unbranded : Intl.Slots := fun _ _ => false
def receiverValue : Objects.Value := .object receiverId
def selectedValue (enabled : Bool) := if enabled then Objects.Value.undef else receiverValue

structure Unbranded (f : Family) (m : Member) : Prop where
  created : Creation.Creates hook (setup f) (some proto) none
    (.normal receiverValue,withReceiver f)
  installed : Shadow f true
  inherited : Search (dirty f true) receiverId (key m.name) 2 (some ⟨proto,m.property⟩)
  member : HasInstance.ResultOf (membership poison) (dirty f true)
    (.object ctor) receiverValue (.normal true,dirty f true)
  missing : Get poison (dirty f true) receiverId (.symbol localSymbol) receiverValue
    (dirty f true).nodes.length (.normal .undef,dirty f true)
  value : ∀ enabled, Intl.Legacy.unwrap nativeOps enabled f unbranded receiverValue (dirty f true) =
    some (.normal (selectedValue enabled),dirty f true)
  rejected : ∀ enabled (A : Type) (k : ObjectId → List Objects.Value → Store → Option (Outcome Unit A)),
    Intl.Legacy.method nativeOps enabled f unbranded receiverValue [] (dirty f true) k =
      some (.typeError,dirty f true)

theorem unwrapped (f : Family) (m : Member) : Unbranded f m := by
  have member : HasInstance.ResultOf nativeOps.ordinary (dirty f true) (.object nativeOps.ctor)
      (.object receiverId) (.normal true,dirty f true) := HasInstance.run_iff.mp (by cases f <;> kernel_rfl)
  have absent : Get poison (dirty f true) receiverId (.symbol localSymbol) receiverValue
      (dirty f true).nodes.length (.normal .undef,dirty f true) := get_iff.mpr (by cases f <;> kernel_rfl)
  have observed : ∀ enabled, Intl.Legacy.unwrap nativeOps enabled f unbranded receiverValue (dirty f true) =
      some (.normal (selectedValue enabled),dirty f true) := by
    intro enabled
    cases enabled with
    | false => rfl
    | true => exact (Intl.Legacy.inherited (f:=f) (slots:=unbranded) rfl member).trans (get_iff.mp absent)
  refine ⟨.empty,shadow f true,?_,member,absent,observed,?_⟩
  · apply search_iff.mpr; cases m <;> cases f <;> kernel_rfl
  · intro enabled A k
    exact Intl.Legacy.rejects (observed enabled) (by cases enabled <;> rfl) k

end JsProof.Test262.IntlLegacy
