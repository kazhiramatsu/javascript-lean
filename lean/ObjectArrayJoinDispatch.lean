import ObjectArrayJoin

/-! ECMA-262 (2025) §23.1.3.36. A callable property can return
any ECMAScript value. The fallback is the intrinsic function object,
without a second lookup on Object.prototype. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.ArrayJoin

structure Dispatch (S : Type) where
  base : ArraySearch.Ops S
  callable : Heap S → Value → Bool
  call : Heap S → Value → Value → List Value → Option (Outcome S Value)
  intrinsic : Value

variable {S : Type}

def joinKey : Key := .string [106,111,105,110]

def Dispatch.select (ops : Dispatch S) (h : Heap S) (f : Value) : Value :=
  if ops.callable h f then f else ops.intrinsic

def stringify (ops : Dispatch S) (h : Heap S) (receiver : Value) : Option (Outcome S Value) :=
  (ArraySearch.toObject ops.base h receiver).bind fun boxed =>
    Outcome.bind boxed fun i t =>
      (ops.base.get t i joinKey).bind fun found =>
        Outcome.bind found fun method u =>
          ops.call u (ops.select u method) (.object i) []

inductive Stringifies (ops : Dispatch S) (h : Heap S) (receiver : Value) : Outcome S Value → Prop
  | typeError : ArraySearch.toObject ops.base h receiver = some (.typeError,t) →
      Stringifies ops h receiver (.typeError,t)
  | thrown : ArraySearch.toObject ops.base h receiver = some (.throwValue e,t) →
      Stringifies ops h receiver (.throwValue e,t)
  | readError : ArraySearch.toObject ops.base h receiver = some (.normal i,t) →
      ops.base.get t i joinKey = some (.typeError,u) →
      Stringifies ops h receiver (.typeError,u)
  | getter : ArraySearch.toObject ops.base h receiver = some (.normal i,t) →
      ops.base.get t i joinKey = some (.throwValue e,u) →
      Stringifies ops h receiver (.throwValue e,u)
  | dispatch : ArraySearch.toObject ops.base h receiver = some (.normal i,t) →
      ops.base.get t i joinKey = some (.normal method,u) →
      ops.call u (ops.select u method) (.object i) [] = some out → Stringifies ops h receiver out

variable {ops : Dispatch S} {h t u : Heap S} {receiver f : Value} {i : ObjectId}
  {result out : Outcome S Value}

theorem after_get (boxed : ArraySearch.toObject ops.base h receiver = some (.normal i,t))
    (prop : ops.base.get t i joinKey = some (.normal f,u)) :
    stringify ops h receiver = ops.call u (ops.select u f) (.object i) [] := by
  rw [stringify,boxed]
  dsimp only [Option.bind,Outcome.bind]
  rw [prop]

theorem selected (boxed : ArraySearch.toObject ops.base h receiver = some (.normal i,t))
    (prop : ops.base.get t i joinKey = some (.normal f,u)) (works : ops.callable u f = true) :
    stringify ops h receiver = ops.call u f (.object i) [] := by
  rw [after_get boxed prop,Dispatch.select,ite_eq_left works]

theorem fallback (boxed : ArraySearch.toObject ops.base h receiver = some (.normal i,t))
    (prop : ops.base.get t i joinKey = some (.normal f,u)) (skip : ops.callable u f = false) :
    stringify ops h receiver = ops.call u ops.intrinsic (.object i) [] := by
  rw [after_get boxed prop,Dispatch.select,skip]; rfl

theorem stringify_iff : stringify ops h receiver = some out ↔ Stringifies ops h receiver out := by
  constructor
  · intro ok
    obtain ⟨⟨reply,next⟩,boxed,left⟩ := Assign.bind_some_iff.mp ok
    cases reply with
    | typeError => cases left; exact .typeError boxed
    | throwValue => cases left; exact .thrown boxed
    | normal i =>
      obtain ⟨⟨method,after⟩,found,last⟩ := Assign.bind_some_iff.mp left
      cases method with
      | typeError => cases last; exact .readError boxed found
      | throwValue => cases last; exact .getter boxed found
      | normal f => exact .dispatch boxed found last
  · intro ran
    cases ran with
    | typeError boxed | thrown boxed => rw [stringify,boxed]; rfl
    | readError boxed failed | getter boxed failed =>
      rw [stringify,boxed]
      dsimp only [Option.bind,Outcome.bind]
      rw [failed]
    | dispatch boxed found called => rw [after_get boxed found,called]

theorem Stringifies.deterministic (left : Stringifies ops h receiver out)
    (right : Stringifies ops h receiver result) : out = result :=
  Option.some.inj ((stringify_iff.mpr left).symm.trans (stringify_iff.mpr right))

end JsProof.Objects.ArrayJoin
