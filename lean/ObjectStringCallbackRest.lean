import ObjectArrayCreate
import IteratorSpread

/-! A rest parameter with no leading formals creates a dense array
of the entire argument list. The unmodified array iterator sees its
elements once in order and one final done result. The same ordinary
this-binding rule applies to a function expression and an ordinary
callback invoked with an undefined thisArgument. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings.CallbackLog

def bindThis (strict : Bool) (global : ObjectId) : Value :=
  if strict then .undef else .object global

theorem strictThis (g : ObjectId) : bindThis true g = .undef := rfl
theorem sloppyThis (g : ObjectId) : bindThis false g = .object g := rfl
theorem distinct (g : ObjectId) : bindThis true g ≠ bindThis false g := by
  intro eq; cases eq

def rest (items : List Value) := Arrays.literal (some 1) (items.map some)

def iterator : Spread.Ops (List Value) Empty Unit Unit (Option Value) Value where
  method s := (.ok (),s)
  iterator s _ := (.ok (),s)
  capture s _ := (.ok (),s)
  advance s _ _ := (.ok s.head?,s.tail)
  done s v := (.ok v.isNone,s)
  value s v := (.ok (v.getD .undef),s)

def spread (vs : List Value) := Spread.expand iterator vs (vs.length+1)

theorem expands (vs : List Value) :
    spread vs = some ⟨.exhausted,[],vs⟩ := by
  have aux : Spread.collect iterator ⟨(),()⟩ vs (vs.length+1) =
      some ⟨.exhausted,[],vs⟩ := by
    induction vs with
    | nil => rfl
    | cons v vs ih =>
      change (Spread.collect iterator ⟨(),()⟩ vs (vs.length+1)).map
        (Spread.Receipt.prepend v) = _
      rw [ih]
      rfl
  exact aux

theorem expanded (vs : List Value) :
    Spread.Expands iterator vs ⟨.exhausted,[],vs⟩ :=
  Spread.expand_sound (expands vs)

def element : List Value → Nat → Option Value
  | [],_ => none
  | v :: _,0 => some v
  | _ :: vs,i+1 => element vs i

theorem dense {vs : List Value} (valid : rest vs = some o) :
    Arrays.lengthOf o = some (vs.length,true) ∧
    ∀ i, i < Arrays.maxLength →
      o.own (Assign.indexKey i) = (element vs i).map Descriptor.fresh := by
  have size := Arrays.literal_length valid
  rw [List.length_map] at size
  refine ⟨size.1,?_⟩
  intro i small
  rw [Arrays.literal_slot valid i small]
  have slot : Arrays.slot (vs.map some) i = element vs i := by
    clear valid size small
    induction vs generalizing i with
    | nil => rfl
    | cons v vs ih =>
      cases i with
      | zero => rfl
      | succ i => exact ih i
  rw [slot]

end JsProof.Objects.Strings.CallbackLog
