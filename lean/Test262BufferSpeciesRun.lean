import ObjectBufferSliceSpecies
import Test262BufferSlotsDecode

/-!
Record every checked result in order and thread species writes, allocations and saved
references across calls. Both modes have identical effects on these writable properties.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferSpecies
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers

open JsProof.Objects.Buffers.Slice


inductive Expect where
  | rejected | saved | prototype (shared : Bool)
  | bytes (expected : Datum)
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Action where
  | write (key : Place) (v : Objects.Value)
  | observe (expected : Expect)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Program where
  shared : Bool
  length : Nat
  body : Body
  actions : List Action
  deriving Repr, DecidableEq, Lean.ToExpr

def Program.window (p : Program) := interval p.length .nan none

def accepts (shared : Bool) (t : Store) : Slice.Result → Expect → Bool
  | .selectionError, .rejected
  | .constructed _ _ (.refuse _), .rejected => true
  | .constructed _ b (.ready _), .saved => t.extra == some b.id
  | .constructed _ b (.ready _), .prototype s =>
    s == shared && (t.node b.id).bind Object.prototype == some 2
  | .constructed _ b (.ready _), .bytes v =>
    match b.slots with
    | some k => BufferSlots.query (.byteLength shared) k (some v)
    | none => false
  | _, _ => false

def execute (p : Program) : List Action → Store → Option (List Slice.Result × Store)
  | [], h => some ([],h)
  | .write key v :: rest, h =>
    (put key v h).bind (execute p rest)
  | .observe test :: rest, h =>
    match invoke p.shared p.length p.window p.body h with
    | none => none
    | some (r,t) =>
      if accepts p.shared t r test then
        (execute p rest t).map fun y => (r :: y.1,y.2)
      else none

inductive Steps (p : Program) :
    List Action → Store → List Slice.Result × Store → Prop where
  | done : Steps p [] h ([],h)
  | write : Wrote key v h t → Steps p rest t out →
      Steps p (.write key v :: rest) h out
  | observe : Invoked p.shared p.length p.window p.body h (r,t) →
      accepts p.shared t r test = true → Steps p rest t (rs,u) →
      Steps p (.observe test :: rest) h (r :: rs,u)

theorem execute_iff : execute p actions h = some out ↔ Steps p actions h out := by
  constructor
  · intro ok
    induction actions generalizing h out with
    | nil => cases ok; exact .done
    | cons a rest ih =>
      cases a with
      | write key v =>
        rw [execute] at ok
        cases why : put key v h with
        | none => rw [why] at ok;cases ok
        | some t =>
          rw [why] at ok
          exact .write (put_iff.mp why) (ih ok)
      | observe test =>
        rw [execute] at ok
        cases sel : invoke p.shared p.length p.window p.body h with
        | none => rw [sel] at ok;cases ok
        | some y =>
          obtain ⟨r,t⟩ := y
          rw [sel] at ok
          dsimp only at ok
          cases chk : accepts p.shared t r test with
          | false => rw [chk] at ok;cases ok
          | true =>
            rw [ite_eq_left chk] at ok
            cases next : execute p rest t with
            | none => rw [next] at ok;cases ok
            | some z =>
              obtain ⟨rs,u⟩ := z
              rw [next] at ok
              cases ok
              exact .observe (invoke_iff.mp sel) chk (ih next)
  · intro ok
    induction ok with
    | done => rfl
    | write step _ ih => rw [execute,put_iff.mpr step];exact ih
    | observe sel chk _ ih =>
      rw [execute,invoke_iff.mpr sel]
      dsimp only
      rw [ite_eq_left chk,ih]
      rfl

def run (_strict : Bool) (p : Program) := execute p p.actions initial

def Runs (_strict : Bool) (p : Program) := Steps p p.actions initial

theorem run_iff {strict p out} : run strict p = some out ↔ Runs strict p out :=
  execute_iff

def probes : List Action → Nat
  | [] => 0
  | .write _ _ :: rest => probes rest
  | .observe _ :: rest => probes rest + 1

theorem Steps.count {p actions h out} (ok : Steps p actions h out) :
    out.1.length = probes actions := by
  induction ok with
  | done => rfl
  | write _ _ ih => exact ih
  | observe _ _ _ ih => exact congrArg Nat.succ ih

theorem Steps.stored {p actions h out} (ok : Steps p actions h out)
    {v} (observed : actions = .observe (.bytes v) :: rest) :
    ∃ c b n t k, Invoked p.shared p.length p.window p.body h (.constructed c b (.ready n),t) ∧
      b.slots = some k ∧ BufferSlots.Observes (.byteLength p.shared) k (some v) := by
  subst actions
  cases ok with
  | @observe _ r _ _ _ _ _ call checked _ =>
    cases r with
    | selectionError => cases checked
    | constructed c b d =>
      cases d with
      | refuse => cases checked
      | ready n =>
        rw [accepts] at checked
        cases slots : b.slots with
        | none => rw [slots] at checked;cases checked
        | some k =>
          rw [slots] at checked
          exact ⟨c,b,n,_,k,call,slots,BufferSlots.query_iff.mp checked⟩

end JsProof.Test262.BufferSpecies
