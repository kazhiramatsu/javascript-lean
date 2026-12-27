import ObjectOutcomeTrace
import ObjectStringConversion

/-! ECMA-262 (2025) §22.2.7.1. Dynamic exec dispatch. Calls receive
exactly the original matcher and one String. Only objects and null are
valid normal results. The branded builtin path is an explicit parameter. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpExec
open Values (Text)
open Outcome (after Follows Then)

def execKey := Key.string [101,120,101,99]
def zeroKey := Key.string [48]
def lastKey := Key.string [108,97,115,116,73,110,100,101,120]

structure Ops (S : Type) where
  strings : Strings.Ops S
  getter : Calls S
  setter : Calls S
  fuel : Nat
  branded : Heap S → ObjectId → Bool
  builtin : Heap S → ObjectId → Text → Option (Outcome S (Option ObjectId))

variable {S : Type} {ops : Ops S} {h : Heap S} {r : ObjectId} {s : Text}

def get (ops : Ops S) (h : Heap S) (r : ObjectId) (k : Key) :=
  Objects.get ops.getter h r k (.object r) ops.fuel

def Read (ops : Ops S) (h : Heap S) (r : ObjectId) (k : Key) :=
  Get ops.getter h r k (.object r) ops.fuel

theorem read_iff : get ops h r k = some out ↔ Read ops h r k out := get_iff.symm

def accept (v : Value) (h : Heap S) : Outcome S (Option ObjectId) :=
  match v with
  | .primitive .null => (.normal none,h)
  | .object i => (.normal (some i),h)
  | _ => (.typeError,h)

theorem invalid {v : Value} (notNull : v ≠ .primitive .null) (primitive : ∀ i, v ≠ .object i) :
    accept v h = (.typeError,h) := by
  cases v with
  | primitive d => cases d <;> first | rfl | exact False.elim (notNull rfl)
  | symbol => rfl
  | object i => exact False.elim (primitive i rfl)

def call (ops : Ops S) (r : ObjectId) (s : Text) (v : Value) (h : Heap S) :=
  ops.strings.conversion.call h v (.object r) [.primitive (.text s)]

def dispatch (ops : Ops S) (r : ObjectId) (s : Text) (v : Value) (h : Heap S) :
    Option (Outcome S (Option ObjectId)) :=
  if ops.strings.conversion.callable h v then
    after (call ops r s v h) fun result t => some (accept result t)
  else if ops.branded h r then ops.builtin h r s
  else some (.typeError,h)

inductive Dispatch (ops : Ops S) (r : ObjectId) (s : Text) (v : Value) (h : Heap S) :
    Outcome S (Option ObjectId) → Prop where
  | user : ops.strings.conversion.callable h v = true →
      Then (call ops r s v h) (fun value t result => accept value t = result) out →
      Dispatch ops r s v h out
  | builtin : ops.strings.conversion.callable h v = false → ops.branded h r = true →
      ops.builtin h r s = some out → Dispatch ops r s v h out
  | unbranded : ops.strings.conversion.callable h v = false → ops.branded h r = false →
      Dispatch ops r s v h (.typeError,h)

theorem dispatch_iff : dispatch ops r s v h = some out ↔ Dispatch ops r s v h out := by
  have user := Outcome.then_iff (first := call ops r s v h) (out := out)
    (run := fun result t => some (accept result t))
    (next := fun result t target => accept result t = target)
    (fun _ _ => ⟨Option.some.inj,congrArg some⟩)
  constructor
  · unfold dispatch
    split
    next yes => exact fun hit => .user yes (user.mp hit)
    next no =>
      split
      next yes => exact fun hit => .builtin (Bool.eq_false_iff.mpr no) yes hit
      next absent =>
        intro eq;cases eq
        exact .unbranded (Bool.eq_false_iff.mpr no) (Bool.eq_false_iff.mpr absent)
  · intro d
    cases d with
    | user yes called => rw [dispatch,ite_eq_left yes];exact user.mpr called
    | builtin no yes ran => rw [dispatch,no,ite_eq_right (by decide),ite_eq_left yes];exact ran
    | unbranded no absent => rw [dispatch,no,ite_eq_right (by decide),absent];rfl

def run (ops : Ops S) (h : Heap S) (r : ObjectId) (s : Text) :=
  after (get ops h r execKey) (dispatch ops r s)

def Executes (ops : Ops S) (h : Heap S) (r : ObjectId) (s : Text) :=
  Follows (Read ops h r execKey) (Dispatch ops r s)

theorem run_iff : run ops h r s = some out ↔ Executes ops h r s out :=
  Outcome.after_iff (fun _ => read_iff) (fun _ _ => dispatch_iff)

theorem deterministic (a : Executes ops h r s x) (b : Executes ops h r s y) :
    x = y := Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

end JsProof.Objects.RegExpExec
