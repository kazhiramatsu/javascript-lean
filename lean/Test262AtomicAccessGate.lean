import ObjectTypedArrayElement

/-!
ECMA-262 (2025) §§25.4.3.1–3 and 25.4.3.14. Start after evaluation of the argument list. The receiver records the typed array slots and capacity observed during validation. The index argument is a computation for ToIndex and may change external state. This module stops before value conversion and before any data event.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicAccess
open JsProof.Objects.TypedArrays (Element Witness Fixed)


/-- Before the shared-memory algorithm, distinguish a waiting operation
from notify. The latter can validate private storage and later report zero. -/
inductive Op where
  | load | store | exchange | compareExchange | add | sub | band | bor | bxor
  | notify | wait | waitAsync
  deriving Lean.ToExpr, DecidableEq, Repr

def Op.name : Op → String
  | .load => "load" | .store => "store" | .exchange => "exchange"
  | .compareExchange => "compareExchange" | .add => "add" | .sub => "sub"
  | .band => "and" | .bor => "or" | .bxor => "xor"
  | .notify => "notify" | .wait => "wait" | .waitAsync => "waitAsync"

def Op.waits : Op → Bool
  | .wait | .waitAsync => true
  | _ => false

def Op.waitable : Op → Bool
  | .notify => true
  | op => op.waits

def Op.accepts (op : Op) (e : Element) : Bool :=
  match e with
  | .int32 | .bigInt64 => true
  | .int8 | .int16 | .uint8 | .uint16 | .uint32 | .bigUint64 => !op.waitable
  | .clamped | .float16 | .float32 | .float64 => false

structure Target where
  slots : Option Witness
  shared : Bool

structure Checked where
  record : Witness
  count : Nat

def validate (op : Op) (x : Target) : Option Checked :=
  match x.slots with
  | none => none
  | some w =>
    match w.length with
    | none => none
    | some n =>
      if op.accepts w.view.element then
        if op.waits && !x.shared then none else some ⟨w,n⟩
      else none

theorem checked_iff {op x c} : validate op x = some c ↔
    x.slots = some c.record ∧ c.record.length = some c.count ∧
    op.accepts c.record.view.element = true ∧ (op.waits = true → x.shared = true) := by
  constructor
  · intro accepted
    rw [validate] at accepted
    cases h : x.slots <;> rw [h] at accepted
    · cases accepted
    rename_i w
    dsimp only at accepted
    cases k : w.length <;> rw [k] at accepted
    · cases accepted
    dsimp only at accepted
    cases a : op.accepts w.view.element <;> rw [a] at accepted
    · cases accepted
    cases b : op.waits <;> cases s : x.shared <;> rw [b,s] at accepted <;> cases accepted
    · exact ⟨rfl,k,a,fun no => Bool.noConfusion no⟩
    · exact ⟨rfl,k,a,fun _ => rfl⟩
    · exact ⟨rfl,k,a,fun _ => rfl⟩
  · rintro ⟨slots,length,kind,shared⟩
    simp only [validate,slots,length,kind]
    cases b : op.waits
    · rfl
    · rw [shared b]; rfl

inductive Fault where
  | typeError | rangeError | test262Error
  deriving Lean.ToExpr, DecidableEq, Repr

structure Location where
  record : Witness
  index : Nat
  offset : Nat

def Checked.loc (c : Checked) (i : Nat) : Location :=
  ⟨c.record,i,i * c.record.view.element.bytes + c.record.view.offset⟩

/-- The transition may coerce an index in an arbitrary external state.
Only its successful continuation can access data bytes, convert further
arguments, allocate a waiting promise, or enter a waiter list. -/
abbrev Request (S : Type) := S → Except Fault Nat × S

def access (op : Op) (x : Target) (request : Request S) (s : S) :
    Except Fault Location × S :=
  match validate op x with
  | none => (.error .typeError,s)
  | some c =>
    match request s with
    | (.error e,t) => (.error e,t)
    | (.ok i,t) =>
      if i < c.count then (.ok (c.loc i),t) else (.error .rangeError,t)

def invoke (op : Op) (x : Target) (request : Request S)
    (resume : Location → S → Except Fault A × S) (s : S) : Except Fault A × S :=
  match access op x request s with
  | (.error e,t) => (.error e,t)
  | (.ok loc,t) => resume loc t

theorem stopped {op x request s t f} (h : access op x request s = (.error f,t))
    (resume : Location → S → Except Fault A × S) :
    invoke op x request resume s = (.error f,t) := by rw [invoke,h]

theorem before_index (bad : validate op x = none) (request : Request S) (s : S) :
    access op x request s = (.error .typeError,s) := by rw [access,bad]

theorem index_throw {request : Request S} (valid : validate op x = some c)
    (coerced : request s = (.error e,t)) :
    access op x request s = (.error e,t) := by rw [access,valid,coerced]

theorem too_large {request : Request S} (valid : validate op x = some c)
    (coerced : request s = (.ok i,t)) (large : c.count ≤ i) :
    access op x request s = (.error .rangeError,t) := by
  rw [access,valid,coerced]
  exact ite_eq_right (Nat.not_lt_of_ge large)

theorem reached_iff {request : Request S} :
    access op x request s = (.ok loc,t) ↔
      ∃ c i, validate op x = some c ∧ request s = (.ok i,t) ∧ i < c.count ∧ loc = c.loc i := by
  constructor
  · intro got
    cases valid : validate op x with
    | none => rw [before_index valid] at got; cases got
    | some c =>
      obtain ⟨r,u,coerce⟩ : ∃ r u, request s = (r,u) := ⟨_,_,rfl⟩
      cases r with
      | error f => rw [index_throw valid coerce] at got; cases got
      | ok i =>
        by_cases inside : i < c.count
        · rw [access,valid,coerce] at got
          simp only [ite_eq_left inside] at got
          cases got
          exact ⟨c,i,rfl,coerce,inside,rfl⟩
        · rw [too_large valid coerce (Nat.le_of_not_lt inside)] at got
          cases got
  · rintro ⟨c,i,valid,coerce,inside,rfl⟩
    rw [access,valid,coerce]
    exact ite_eq_left inside

/-- For a fixed live typed array the successful address fits entirely
in the witnessed byte block. Revalidation after side effects is separate. -/
theorem fixed_span {a : Fixed} {request : Request S}
    (got : access op ⟨some a.record,shared⟩ request s = (.ok loc,t)) (little : Bool) :
    loc.record = a.record ∧ loc.offset = (a.span little loc.index).start ∧
      loc.offset + a.kind.bytes ≤ a.size := by
  obtain ⟨c,i,valid,_,inside,rfl⟩ := reached_iff.mp got
  obtain ⟨record,live,_,_⟩ := checked_iff.mp valid
  have recEq : a.record = c.record := Option.some.inj record
  rw [← recEq,a.length] at live
  have lenEq : a.count = c.count := Option.some.inj live
  rw [← lenEq] at inside
  unfold Checked.loc
  rw [← recEq]
  exact ⟨rfl,rfl,a.inside inside little⟩

end JsProof.Test262.AtomicAccess
