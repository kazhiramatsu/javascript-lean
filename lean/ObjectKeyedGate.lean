import ObjectKeyedKey

/-!
Shared internal-slot gate for keyed collection methods. The receiver
is the explicit this value, not necessarily the object used to resolve
the method. The failure branch is independent of the callback, the
arguments and every later operation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Keyed
open Values

inductive Method where
  | add | set | get | has | delete | clear | size | keys | values | entries | forEach
  | difference | intersection | symmetricDifference | union
  | isSubsetOf | isSupersetOf | isDisjointFrom
  deriving Repr, DecidableEq, Lean.ToExpr

def Method.label : Method → String
  | .add => "add" | .set => "set" | .get => "get" | .has => "has"
  | .delete => "delete" | .clear => "clear" | .size => "size"
  | .keys => "keys" | .values => "values" | .entries => "entries" | .forEach => "forEach"
  | .difference => "difference" | .intersection => "intersection"
  | .symmetricDifference => "symmetricDifference" | .union => "union"
  | .isSubsetOf => "isSubsetOf" | .isSupersetOf => "isSupersetOf"
  | .isDisjointFrom => "isDisjointFrom"

def Method.supported (k : Kind) : Method → Bool
  | .add => !k.paired
  | .set | .get => k.paired
  | .has | .delete => true
  | .clear | .size | .keys | .values | .entries | .forEach => !k.weak
  | _ => decide (k = .set)

def Method.all : List Method :=
  [.add,.set,.get,.has,.delete,.clear,.size,.keys,.values,.entries,.forEach,
   .difference,.intersection,.symmetricDifference,.union,.isSubsetOf,.isSupersetOf,.isDisjointFrom]

def Method.fromName (label : String) : Option Method :=
  Method.all.find? fun m => decide (m.label = label)

abbrev Slots := ObjectId → Option Kind

def slot (slots : Slots) : Value → Option Kind
  | .object i => slots i
  | _ => none

def HasSlot (slots : Slots) (kind : Kind) (self : Value) : Prop :=
  ∃ i, self = .object i ∧ slots i = some kind

variable {S A : Type} {self : Value} {kind : Kind} {slots : Slots} {h : Heap S}
  {k : ObjectId → Option (Outcome S A)}

/-- Continuations include all remaining method-specific behavior. -/
def enter (slots : Slots) (kind : Kind) (self : Value) (h : Heap S)
    (next : ObjectId → Option (Outcome S A)) : Option (Outcome S A) :=
  match self with
  | .object i => if slots i = some kind then next i else some (.typeError,h)
  | _ => some (.typeError,h)

theorem has_slot_iff : slot slots self = some kind ↔ HasSlot slots kind self := by
  constructor
  · intro ok
    cases self with
    | object i => exact ⟨i,rfl,ok⟩
    | _ => cases ok
  · rintro ⟨_,rfl,ok⟩;exact ok

theorem before_body (bad : slot slots self ≠ some kind) :
    enter slots kind self h k = some (.typeError,h) := by
  cases self with
  | object i => rw [enter,ite_eq_right (show slots i ≠ some kind from bad)]
  | _ => rfl

theorem accepted {i : ObjectId} (yes : slots i = some kind) :
    enter slots kind (.object i) h k = k i := by
  rw [enter,ite_eq_left yes]

theorem before_iff :
    (∀ next : ObjectId → Option (Outcome S A),
      enter slots kind self h next = some (.typeError,h)) ↔ ¬ HasSlot slots kind self := by
  constructor
  · rintro all ⟨i,rfl,ok⟩
    have no := all (fun _ => none)
    rw [accepted ok] at no
    cases no
  · intro bad _
    exact before_body fun yes => bad (has_slot_iff.mp yes)

theorem crossed {i : ObjectId} {other : Kind} (read : slots i = some other)
    (bad : other ≠ kind) : enter slots kind (.object i) h k = some (.typeError,h) := by
  apply before_body
  intro eq
  exact bad (Option.some.inj (read.symm.trans eq))

theorem primitive (d : Datum) : enter slots kind (.primitive d) h k = some (.typeError,h) := rfl

end JsProof.Objects.Keyed
