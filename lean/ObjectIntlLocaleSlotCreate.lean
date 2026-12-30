import ObjectIntlLocaleSlotName

/-!
Locale slot initialization. For a supplied string option derive the actual
GetOption read path on a one-property literal and the primitive ToString.
The constructor and accessor proofs quantify over admitted spellings.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LocaleSlot
open Values (Text)
open Locales (text)
open Options (ascii field)
open TagOrder (guarded)
open LocaleOptions (Kind)
open Subclass (Memory)
open ConstructorRealm (instanceObject)

def options (k : LocaleOptions.Kind) (v : Text) : Memory :=
  ⟨[{},k.target.literalBag (text v)],()⟩

def OptionRead (a : Add) : Prop :=
  ∀ k v, a.choose = some (k,v) →
    k.Valid v ∧
    (∀ call, Options.ReadTo .locale call (options k v) 1 k.key (text v) (Options.keys .locale)) ∧
    ∀ ops, Strings.Coerced ops (options k v) (text v) .string ops.codec.asText
      (.normal v,options k v)

theorem primitive {S} (ops : Strings.Ops S) (h : Heap S)
    {s : Text} (ready : Strings.allowed s = true) :
    Strings.Coerced ops h (text s) .string ops.codec.asText (.normal s,h) := by
  have direct : ops.codec.asText (text s) = some (.normal s) := by
    change (if Strings.allowed s then some (Completion.normal s) else none) = _
    rw [ready]; rfl
  exact .value (Conversion.Exotic.run_iff.mp (by rfl)) direct

theorem readOption {a : Add} (fit : accepts a = true) : OptionRead a := by
  intro k v selected
  rw [accepts,selected] at fit
  change (Strings.allowed v && k.admits v) = true at fit
  rw [Bool.and_eq_true] at fit
  exact ⟨Kind.admits_iff.mp fit.2,fun call =>
    (Options.literal_data k.target (text v)).read (i:=1) (h:=options k v)
      rfl rfl (LocaleOptions.reached k) call,fun ops => primitive ops _ fit.1⟩

def Created (s : Text) (a : Add) (result : Slot) : Prop :=
  ∃ base, Read s base ∧ OptionRead a ∧ valid result = true ∧ result = override base a

theorem created {s a result} (ok : construct s a = some result) : Created s a result := by
  obtain ⟨base,tag,next⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨ready,e⟩ := guarded next
  cases e
  rw [Bool.and_eq_true] at ready
  exact ⟨base,read_ok tag,readOption ready.1,ready.2,rfl⟩


/-- Reserve 6 for an earlier locale, 7 for its options, and 8 for the
new instance. Only the receiver and argument identities are observable. -/
def bag (a : Add) :=
  match a.choose with
  | none => ({} : Object)
  | some (k,s) => k.target.literalBag (text s)

def inputHeap (a : Add) := (TagOrder.instanceHeap.allocate (bag a)).2
def finalHeap (a : Add) := Subclass.created (inputHeap a) 2
def stamped := register TagOrder.brand 8 .locale

def args (v : Value) (a : Add) : List Value :=
  match a with
  | .unchanged => [v]
  | _ => [v,.object 7]

def say (a : Add) (id : Nat) (s : Text) : Option (Outcome Unit Value) :=
  enter stamped Service.locale.name (.object id) [] (finalHeap a) fun _ _ h =>
    some (.normal (text s),h)

structure Direct (v : Value) (a : Add) (x : Slot) : Prop where
  allocated : Subclass.Uses .locale (inputHeap a) 3 2 (args v a)
  fresh : (inputHeap a).node 8 = none
  extensible : ∃ o, (finalHeap a).node 8 = some o ∧ o.extensible = true
  prototype : ∀ r, Lineage.objectGet r (finalHeap a) (.object 8) =
    some (.normal (.object 2),finalHeap a)
  brand : initialized stamped Service.locale.name (.object 8) = true
  method : Get Temporal.Target.plain (finalHeap a) 8 (field "toString") (.object 8) 2
    (.normal (.object 4),finalHeap a)
  said : say a 8 x.tag = some (.normal (text x.tag),finalHeap a)
  old : ∀ t, say a 6 t = some (.normal (text t),finalHeap a)
  retained : (finalHeap a).node 6 = some (instanceObject 2)

theorem direct (v a x) : Direct v a x :=
  ⟨Subclass.uses _ _ ⟨_,.own (o:=Subclass.ctor) rfl (Object.own_put _ _ _),.data⟩,
    rfl,⟨instanceObject 2,rfl,rfl⟩,fun _ => rfl,rfl,
    ⟨_,.parent (o:=instanceObject 2) rfl rfl rfl
      (.own (o:=Subclass.proto "toString" false) rfl (Object.own_put _ _ _)),.data⟩,rfl,
    fun _ => rfl,rfl⟩

end JsProof.Objects.Intl.LocaleSlot
