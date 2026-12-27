import Test262DataViewHelpersMake
import NumberPrecision

/-! The counter hook is the sole writer of a local numeric binding.
Its write is reconstructed from the unique invocation in the real
conversion log. The constructor observes the disconnected buffer only
after this invocation, even for a zero-byte buffer. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DataViewHelpers
open Objects DataViews Construction
open DataViewRange (State)

structure Counter where
  first : Nat
  add : Nat
  offset : Nat
  bytes : Nat
  error : DataViewDirect.Thrown
  expected : Nat
  deriving Repr, Lean.ToExpr

def methodId := DataViewDirect.initialStore.next
def withMethod := (DataViewDirect.initialStore.push .plain).push .function
def bufferId := withMethod.next

def Counter.before (c : Counter) : State :=
  {heap := withMethod.push (.buffer (.live c.bytes))}

def Counter.removed (c : Counter) : State :=
  {c.before with detached := [bufferId]}

def Counter.returned (c : Counter) := Values.Number.ofNat c.offset

def Counter.args (c : Counter) : DataViewDirect.Operands :=
  let hook : DataViewBytes.Method := ⟨methodId,.valueOf,.number c.returned⟩
  ⟨c.removed,.object bufferId,⟨.result (toIndex c.returned),some hook⟩,none⟩

def Counter.after (c : Counter) : State :=
  {c.removed with invoked := [(methodId,.valueOf)]}

def Counter.small (c : Counter) := c.first ≤ 4096 ∧ c.add ≤ 4096 ∧ c.offset ≤ 4096

def Counter.verdict (c : Counter) (fault : Fault) (t : State) :=
  c.error.accepts t fault &&
    (decide (t.invoked = [(methodId,DataViewRange.Hook.valueOf)]) &&
      decide (Values.Number.ofNat (c.first+c.add) = Values.Number.ofNat c.expected))

def counter (c : Counter) : Bool :=
  decide (c.first ≤ 4096 ∧ c.add ≤ 4096 ∧ c.offset ≤ 4096) &&
    match c.args.execute true with
    | (.error fault,t) => c.verdict fault t
    | _ => false

theorem disconnect (c : Counter) :
    c.before.detach bufferId = some c.removed ∧
    c.removed.heap = c.before.heap ∧ c.removed.observe bufferId = .detached ∧
    (∀ i, i ≠ bufferId → c.removed.observe i = c.before.observe i) :=
  ⟨rfl,rfl,rfl,fun _ other => DataViewRange.other_buffer
    (h := c.before) (t := c.removed) (id := bufferId) rfl other⟩

theorem counter_converted {c : Counter} (small : c.small) :
    DataViewDirect.convert c.args.offset c.removed = (.ok c.offset,c.after) := by
  change (toIndex (Values.Number.ofNat c.offset),c.after) = _
  rw [index_natural (Nat.le_trans small.2.2 (by decide))]

theorem counter_result {c : Counter} (small : c.small) :
    c.args.execute true = (.error .detachedBefore,c.after) :=
  DataViewDirect.detached_before_length (id := bufferId) rfl (counter_converted small) rfl

theorem addition_exact {c : Counter} (small : c.small) :
    (Values.Number.ofNat (c.first+c.add)).finiteUnits = some (false,(c.first+c.add)*2^1074) :=
  Values.Number.natural_exact
    (Nat.le_trans (Nat.add_le_add small.1 small.2.1) (by decide))

structure Counted (c : Counter) : Prop where
  small : c.small
  removed : c.before.detach bufferId = some c.removed
  executed : Constructs (c.args.input true) DataViewDirect.fresh c.removed
    (.error .detachedBefore,c.after)
  called : c.after.invoked = [(methodId,.valueOf)]
  exception : c.error.accepts c.after .detachedBefore = true
  observed : Values.Number.ofNat (c.first+c.add) = Values.Number.ofNat c.expected

theorem counter_iff : counter c = true ↔ Counted c := by
  rw [counter,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨small,checked⟩
    have executed := counter_result (c := c) small
    rw [executed] at checked
    dsimp only at checked
    rw [Counter.verdict,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,
      decide_eq_true_eq] at checked
    exact ⟨small,(disconnect c).1,constructs_iff.mp executed,checked.2.1,
      checked.1,checked.2.2⟩
  · intro ok
    refine ⟨ok.small,?_⟩
    rw [counter_result ok.small]
    dsimp only
    rw [Counter.verdict,ok.exception,decide_eq_true ok.called,decide_eq_true ok.observed];rfl

end JsProof.Test262.DataViewHelpers
