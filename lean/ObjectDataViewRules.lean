import ObjectDataView

/-! GetViewValue and SetViewValue through the point of byte access.
The real primitive conversions are parameters. Their state includes
buffer detachment or resizing. Receiver validation precedes either
conversion. The capacity observation follows both conversions. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.DataViews

abbrev Conversion (S α : Type) := S → Except Error α × S

structure Conversions (S : Type) where
  index : Conversion S Nat
  value : Bool → Conversion S Value
  little : Bool
  observe : S → TypedArrays.Observe

structure Access where
  op : Operation
  buffer : ObjectId
  position : Nat
  little : Bool
  payload : Option Value
  deriving Repr, DecidableEq, Lean.ToExpr

abbrev Outcome (S : Type) := Except Failure Access × S

def payload (op : Operation) (input : Conversions S) (h : S) : Except Error (Option Value) × S :=
  if op.write then
    match input.value op.format.big h with
    | (.ok x,t) => (.ok (some x),t)
    | (.error e,t) => (.error e,t)
  else (.ok none,h)

def finish (op : Operation) (input : Conversions S) (obj : ObjectId) (v : Slot) (i : Nat)
    (value : Option Value) (h : S) : Outcome S :=
  match locate v obj (input.observe h v.buffer) op i with
  | .error reason => (.error reason,h)
  | .ok pos => (.ok ⟨op,v.buffer,pos,input.little,value⟩,h)

def prepare (slots : Slots) (receiver : Value) (op : Operation)
    (input : Conversions S) (h : S) : Outcome S :=
  match read slots receiver with
  | none => (.error .brand,h)
  | some (obj,v) =>
    match input.index h with
    | (.error e,t) => (.error (.index e),t)
    | (.ok i,t) => match payload op input t with
      | (.error e,u) => (.error (.value e),u)
      | (.ok value,u) => finish op input obj v i value u

inductive Prepares (slots : Slots) (receiver : Value) (op : Operation)
    (input : Conversions S) (h : S) : Outcome S → Prop where
  | missing : read slots receiver = none → Prepares slots receiver op input h (.error .brand,h)
  | badIndex : read slots receiver = some (obj,v) → input.index h = (.error e,t) →
      Prepares slots receiver op input h (.error (.index e),t)
  | badValue : read slots receiver = some (obj,v) → input.index h = (.ok i,t) →
      payload op input t = (.error e,u) →
      Prepares slots receiver op input h (.error (.value e),u)
  | rejected : read slots receiver = some (obj,v) → input.index h = (.ok i,t) →
      payload op input t = (.ok x,u) →
      locate v obj (input.observe u v.buffer) op i = .error reason →
      Prepares slots receiver op input h (.error reason,u)
  | ready : read slots receiver = some (obj,v) → input.index h = (.ok i,t) →
      payload op input t = (.ok x,u) →
      locate v obj (input.observe u v.buffer) op i = .ok pos →
      Prepares slots receiver op input h (.ok ⟨op,v.buffer,pos,input.little,x⟩,u)

variable {slots : Slots} {receiver : Value} {op : Operation} {input : Conversions S}
  {h t u : S} {out other : Outcome S} {obj i : Nat} {v : Slot} {e : Error}

theorem prepares_iff :
    prepare slots receiver op input h = out ↔ Prepares slots receiver op input h out := by
  constructor
  · rintro rfl
    rw [prepare]
    cases hit : read slots receiver with
    | none => exact .missing hit
    | some pair =>
      obtain ⟨id,slot⟩ := pair
      dsimp only
      cases index : input.index h with
      | mk result t =>
        cases result with
        | error e => exact .badIndex hit index
        | ok i =>
          dsimp only
          cases arg : payload op input t with
          | mk result u =>
            cases result with
            | error e => exact .badValue hit index arg
            | ok x =>
              dsimp only
              rw [finish]
              cases bound : locate slot id (input.observe u slot.buffer) op i with
              | error e => exact .rejected hit index arg bound
              | ok pos => exact .ready hit index arg bound
  · intro ok
    cases ok with
    | missing absent => rw [prepare,absent]
    | badIndex hit index => simp only [prepare,hit,index]
    | badValue hit index arg => simp only [prepare,hit,index,arg]
    | rejected hit index arg bound => simp only [prepare,hit,index,arg,finish,bound]
    | ready hit index arg bound => simp only [prepare,hit,index,arg,finish,bound]

theorem Prepares.unique (a : Prepares slots receiver op input h out)
    (b : Prepares slots receiver op input h other) : out = other :=
  (prepares_iff.mpr a).symm.trans (prepares_iff.mpr b)

theorem Prepares.safe {access : Access}
    (ok : Prepares slots receiver op input h (.ok access,u)) :
    access.op = op ∧ ∃ bytes, input.observe u access.buffer = .live bytes ∧
      access.position + op.format.width ≤ bytes := by
  cases ok with
  | ready _ _ _ bound =>
    obtain ⟨n,live,_,safe⟩ := span_safe bound
    exact ⟨rfl,n,live,safe⟩

theorem missing_first (absent : read slots receiver = none)
    (op : Operation) (input : Conversions S) (h : S) :
    prepare slots receiver op input h = (.error .brand,h) := prepares_iff.mpr (.missing absent)

theorem index_first (hit : read slots receiver = some (obj,v))
    (bad : input.index h = (.error e,t)) (op : Operation) :
    prepare slots receiver op input h = (.error (.index e),t) :=
  prepares_iff.mpr (.badIndex hit bad)

theorem get_ignores_value (get : op.write = false) (input : Conversions S) (t : S) :
    payload op input t = (.ok none,t) := by rw [payload,get];rfl

theorem value_first (hit : read slots receiver = some (obj,v))
    (index : input.index h = (.ok i,t)) (set : op.write = true)
    (bad : input.value op.format.big t = (.error e,u)) :
    prepare slots receiver op input h = (.error (.value e),u) := by
  apply prepares_iff.mpr
  apply Prepares.badValue hit index
  rw [payload,ite_eq_left set,bad]

theorem detached_after_conversion {arg : Option Value}
    (hit : read slots receiver = some (obj,v)) (index : input.index h = (.ok i,t))
    (converted : payload op input t = (.ok arg,u)) (removed : input.observe u v.buffer = .detached) :
    prepare slots receiver op input h = (.error .bounds,u) := by
  apply prepares_iff.mpr
  apply Prepares.rejected hit index converted
  rw [removed,detached]

inductive Getter where
  | buffer | byteLength | byteOffset
  deriving Repr, DecidableEq, Lean.ToExpr

-- §25.3.4.1–3 of the 2025 edition. The buffer remains reachable
-- after detachment, the numeric accessors throw on invalid views.
def get (slots : Slots) (load : TypedArrays.Observe) (receiver : Value) (key : Getter) :
    Except Failure Value :=
  match read slots receiver with
  | none => .error .brand
  | some (obj,v) =>
    match key with
    | .buffer => .ok (.object v.buffer)
    | _ =>
      match v.size obj (load v.buffer) with
      | none => .error .bounds
      | some length =>
        let n := if key = .byteLength then length else v.offset
        .ok (.primitive (.number (Values.Number.ofNat n)))

theorem getter_missing (absent : read slots receiver = none)
    (load : TypedArrays.Observe) (key : Getter) :
    get slots load receiver key = .error .brand := by rw [get,absent]

theorem getter_detached {load : TypedArrays.Observe}
    (hit : read slots receiver = some (obj,v)) (removed : load v.buffer = .detached) :
    get slots load receiver .buffer = .ok (.object v.buffer) ∧
    get slots load receiver .byteLength = .error .bounds ∧
    get slots load receiver .byteOffset = .error .bounds := by
  refine ⟨?_,?_,?_⟩
  · rw [get,hit]
  · rw [get,hit];dsimp only;rw [removed];rfl
  · rw [get,hit];dsimp only;rw [removed];rfl

end JsProof.Objects.DataViews
