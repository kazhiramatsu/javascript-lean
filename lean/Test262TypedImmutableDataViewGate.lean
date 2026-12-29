import ObjectDataViewRules

/-!
Proposal for immutable ArrayBuffers §25.3.1.6. Guard the existing ES2025 DataView preparation, including all offset, value and bounds effects. No result assumes a particular callback, heap, endian or storage function.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TypedImmutableDataView
open JsProof.Values JsProof.Objects
open JsProof.Objects.DataViews (Operation Slot Slots Format Access Conversions Prepares)

namespace Gate

abbrev Protected (S : Type) := S → ObjectId → Bool

inductive Reason where
  | immutable
  | ordinary (failure : DataViews.Failure)
  deriving Repr,DecidableEq

def Reason.error : Reason → DataViews.Error
  | .immutable => .typeError
  | .ordinary f => f.error

abbrev Result (S : Type) := Except Reason Access × S

def lift (out : DataViews.Outcome S) : Result S :=
  match out with
  | (.error e,h) => (.error (.ordinary e),h)
  | (.ok x,h) => (.ok x,h)

/-- Resolve the brand before consulting the buffer. A read never takes
the proposal's new setter rejection branch. -/
def enter (slots : Slots) (locked : Protected S) (receiver : Objects.Value)
    (op : Operation) (input : Conversions S) (h : S) : Result S :=
  match DataViews.read slots receiver with
  | none => (.error (.ordinary .brand),h)
  | some (_,v) =>
    if op.write && locked h v.buffer then (.error .immutable,h)
    else lift (DataViews.prepare slots receiver op input h)

inductive Enters (slots : Slots) (locked : Protected S) (receiver : Objects.Value)
    (op : Operation) (input : Conversions S) (h : S) : Result S → Prop where
  | absent (bad : DataViews.read slots receiver = none) :
      Enters slots locked receiver op input h (.error (.ordinary .brand),h)
  | refused (hit : DataViews.read slots receiver = some (obj,v))
      (write : op.write = true) (immutable : locked h v.buffer = true) :
      Enters slots locked receiver op input h (.error .immutable,h)
  | permitted (hit : DataViews.read slots receiver = some (obj,v))
      (allow : (op.write && locked h v.buffer) = false)
      (done : Prepares slots receiver op input h result) :
      Enters slots locked receiver op input h (lift result)

variable {slots : Slots} {locked : Protected S} {receiver : Objects.Value} {op : Operation}
  {input : Conversions S} {h : S} {obj : ObjectId} {v : Slot}

theorem enter_iff : enter slots locked receiver op input h = out ↔
    Enters slots locked receiver op input h out := by
  constructor
  · rintro rfl
    rw [enter]
    cases hit : DataViews.read slots receiver with
    | none => exact .absent hit
    | some q =>
      obtain ⟨i,w⟩ := q
      change Enters _ _ _ _ _ _ (if op.write && locked h w.buffer then (.error .immutable,h)
        else lift (DataViews.prepare slots receiver op input h))
      cases yes : op.write && locked h w.buffer with
      | true =>
        rw [Bool.and_eq_true] at yes
        exact .refused hit yes.1 yes.2
      | false => exact .permitted hit yes (DataViews.prepares_iff.mp rfl)
  · intro run
    cases run with
    | absent bad => rw [enter,bad]
    | refused hit write no => simp only [enter,hit,write,no,Bool.true_and,ite_true]
    | permitted hit yes done => simp only [enter,hit,yes,Bool.false_eq_true,ite_false,DataViews.prepares_iff.mpr done]

theorem Enters.unique (a : Enters slots locked receiver op input h x)
    (b : Enters slots locked receiver op input h y) : x = y :=
  (enter_iff.mpr a).symm.trans (enter_iff.mpr b)

theorem reader (get : op.write = false) :
    enter slots locked receiver op input h = lift (DataViews.prepare slots receiver op input h) := by
  rw [enter,get]
  cases hit : DataViews.read slots receiver with
  | none => rw [DataViews.missing_first hit];rfl
  | some q => cases q;rfl

theorem refusal (hit : DataViews.read slots receiver = some (obj,v))
    (write : op.write = true) (frozen : locked h v.buffer = true) (callbacks : Conversions S) :
    enter slots locked receiver op callbacks h = (.error .immutable,h) :=
  enter_iff.mpr (.refused hit write frozen)

theorem immutable_iff :
    Enters slots locked receiver op input h (.error .immutable,t) ↔
      t = h ∧ op.write = true ∧
        ∃ obj v, DataViews.read slots receiver = some (obj,v) ∧ locked h v.buffer = true := by
  constructor
  · intro run
    have eq := enter_iff.mpr run
    rw [enter] at eq
    cases hit : DataViews.read slots receiver with
    | none => rw [hit] at eq;cases eq
    | some q =>
      obtain ⟨i,w⟩ := q
      simp only [hit] at eq
      split at eq
      · rename_i yes
        rw [Bool.and_eq_true] at yes
        exact ⟨(Prod.mk.inj eq).2.symm,yes.1,i,w,rfl,yes.2⟩
      · cases e : DataViews.prepare slots receiver op input h with
        | mk c u => rw [e] at eq;cases c <;> cases eq
  · rintro ⟨rfl,write,_,_,hit,yes⟩
    exact .refused hit write yes

def run (after : Access → S → Except DataViews.Error Objects.Value × S) (result : Result S) : Except DataViews.Error Objects.Value × S :=
  match result with
  | (.error reason,state) => (.error reason.error,state)
  | (.ok access,state) => after access state

theorem no_write (hit : DataViews.read slots receiver = some (obj,v))
    (write : op.write = true) (frozen : locked h v.buffer = true)
    (callbacks : Conversions S) (after : Access → S → Except DataViews.Error Objects.Value × S) :
    run after (enter slots locked receiver op callbacks h) = (.error .typeError,h) := by
  rw [refusal hit write frozen]
  rfl

end Gate

end JsProof.Test262.TypedImmutableDataView
