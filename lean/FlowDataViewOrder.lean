import FlowDataViewEvents
import ObjectDataViewRules

/-!
Shared GetViewValue and SetViewValue plan. Each conversion is itself a
plan, allowing object hooks to commit writes before returning or throwing.
The captured internal slots are read before both conversions. The byte
capacity is observed from the state after both conversions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DataViewFlow
open Objects Objects.DataViews Flow.Linear
open Flow
variable {S A B C E : Type} {s t u : S}


abbrev Coerce (S A : Type) := Code S (Except DataViews.Error A)

def Converts (code : Coerce S A) (f : Conversion S A) :=
  ∀ start, effect code start = some (f start)

def argument (op : Operation) (value : Coerce S Objects.Value) : Coerce S (Option Objects.Value) :=
  if op.write then value.bind fun result =>
    match result with
    | .ok x => .done (.ok (some x))
    | .error e => .done (.error e)
  else .done (.ok none)

def position (op : Operation) (input : Conversions S) (obj : ObjectId) (v : Slot)
    (i : Nat) (arg : Option Objects.Value) : Code S (Except Failure Access) :=
  .read fun current =>
    match locate v obj (input.observe current v.buffer) op i with
    | .error why => .done (.error why)
    | .ok offset => .done (.ok ⟨op,v.buffer,offset,input.little,arg⟩)

def ordered (slots : Slots) (receiver : Objects.Value) (op : Operation) (input : Conversions S)
    (index : Coerce S Nat) (value : Coerce S Objects.Value) : Code S (Except Failure Access) :=
  .read fun _ =>
    match DataViews.read slots receiver with
    | none => .done (.error .brand)
    | some (obj,v) => index.bind fun offset =>
      match offset with
      | .error e => .done (.error (.index e))
      | .ok i => (argument op value).bind fun arg =>
        match arg with
        | .error e => .done (.error (.value e))
        | .ok data => position op input obj v i data

variable {slots : Slots} {receiver : Objects.Value} {op : Operation} {input : Conversions S}
  {index : Coerce S Nat} {value : Coerce S Objects.Value} {out : Except Failure Access}

theorem argument_eq (ok : Converts value (input.value op.format.big)) :
    effect (argument op value) s = some (payload op input s) := by
  rw [argument,payload]
  split
  · rw [sequence,ok]
    cases input.value op.format.big s with
    | mk r => cases r <;> rfl
  · rfl

theorem position_eq (obj : ObjectId) (v : Slot) (i : Nat) (arg : Option Objects.Value) :
    effect (position op input obj v i arg) s = some (finish op input obj v i arg s) := by
  rw [position,effect,finish]
  cases locate v obj (input.observe s v.buffer) op i <;> rfl

variable (idx : Converts index input.index)
  (val : Converts value (input.value op.format.big))
include idx val

theorem ordered_eq (slots : Slots) (receiver : Objects.Value) (s : S) :
    effect (ordered slots receiver op input index value) s =
      some (prepare slots receiver op input s) := by
  rw [ordered,effect,prepare]
  cases DataViews.read slots receiver with
  | none => rfl
  | some hit =>
    obtain ⟨obj,v⟩ := hit
    dsimp only
    rw [sequence,idx]
    cases input.index s with
    | mk converted mid =>
      cases converted with
      | error => rfl
      | ok i =>
        dsimp only [Option.bind_eq_bind,Option.bind]
        rw [sequence,argument_eq val]
        cases payload op input mid with
        | mk arg last =>
          cases arg with
          | error => rfl
          | ok x => exact position_eq obj v i x

theorem ordered_iff :
    Trace (ordered slots receiver op input index value) s out t ↔
      Prepares slots receiver op input s (out,t) := by
  rw [Trace,trace_iff,ordered_eq idx val,Option.some.injEq,prepares_iff]

theorem in_bounds {access : Access}
    (ok : Trace (ordered slots receiver op input index value) s (.ok access) t) :
    access.op = op ∧ ∃ bytes, input.observe t access.buffer = .live bytes ∧
      access.position + op.format.width ≤ bytes :=
  ((ordered_iff idx val).mp ok).safe

end JsProof.Test262.DataViewFlow
