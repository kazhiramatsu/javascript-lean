import Test262TypedStaticCustomSyntax

/-!
No constructor argument is trusted. The ordinary custom constructor
receives the source count. Its own selected object may have a different
capacity. A short view fails at validation before the first element Get
on the array-like path. The iterable path still drains its iterator.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedStaticCustom
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedCtorProto.Read (ending)
open TypedCtorBuffer.Read (thrower)
open TypedArrays.Static (Context Input Frame Phase End Ops Runs run)
open TypedArrays.Species (number)
open Assignment.Closing (Hooks)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assign (lengthKey)


open TypedStaticGate (Method)
open TypedArrayStates (Layout targetId target bufferId)
open ByteConversions (Column atIndex)
open DataViews (History Admits Encoding Update)
open TypedArraySetup (Request)

open Iteration.Indexed (Cursor)
open TypedStaticGate (iteratorKey ordinary errorObject intrinsic concrete)
open TypedColumn (normalize image)
open TypedArrays.Static (Compatible)

open TypedArrayIndex (Snapshot region successive)
open TypedArraySetup (factories)
open DataViews (replay recorded)
open TypedStaticValues (State Memory Batch Source)

open TypedStaticStore (slots request record Valid Committed)

def Call.batch (c : Call) (family : Family) : Batch :=
  ⟨.direct family,c.input,true,.absent,.values [] false none⟩

def Call.id (c : Call) :=
  if c.intrinsic then TypedStaticGate.Id.intrinsic else TypedStaticGate.Id.typed

def Lookup (c : Call) (family : Family) :=
  let h := TypedStaticValues.initial c.input
  let m := c.input.method
  Get (TypedStaticValues.call (c.batch family)) h c.id (key m.name) (.object c.id)
    h.nodes.length (.normal (.object m.id),h)

theorem lookup (c : Call) (family : Family) : Lookup c family := by
  change Get _ _ (if c.intrinsic then _ else _) (key c.input.method.name)
    (.object (if c.intrinsic then _ else _)) _ (.normal (.object c.input.method.id),_)
  cases c.intrinsic <;> cases c.input.method <;> exact get_iff.mpr rfl

def base (b : Batch) (n : Nat) :=
  {TypedStaticValues.ops b (TypedStaticValues.reference b) with
    put:=TypedStaticValues.write b.g.big n}

def ops (b : Batch) (n : Nat) (e : Element) (f : Factory) := slots n e f (base b n)

def evaluate (b : Batch) (n : Nat) :=
  run b.context (ops b n (TypedStaticValues.reference b) .passthrough) 60
    (TypedStaticValues.initial b.input) .start

abbrev Result (short : Bool) (b : Batch) (n : Nat) (z : End State) : Prop :=
  TypedStaticValues.Check b z ∧ z.heap.extra.error = none ∧
  if short then
    n < b.input.size ∧ z.phase = .validate ∧ z.status = .typeError ∧ z.heap.extra.raw = []
  else
    b.input.size ≤ n ∧ z.phase = .result ∧ z.status = .normal target ∧
    z.heap.extra.raw.length = b.input.size

def check (b : Batch) (short : Bool) (n : Nat) :=
  match evaluate b n with
  | none => false
  | some z => decide (Result short b n z) && (b.g.members true).all fun e =>
    decide (TypedArrayWrite.isBig e = b.g.big) && (normalize e z.heap.extra.raw).isSome

structure Executed (c : Call) (family : Family) (n : Nat) (short : Bool)
    (e : Element) (f : Factory) (z : End State) : Prop where
  resolved : Lookup c family
  ran : Runs (c.batch family).context (ops (c.batch family) n e f)
    (TypedStaticValues.initial c.input) .start z
  content : TypedArrayWrite.isBig e = (c.batch family).g.big
  done : Result short (c.batch family) n z
  checked : TypedArrays.validate ((ops (c.batch family) n e f).slots z.heap)
    ((ops (c.batch family) n e f).load z.heap) target = .normal (record n e f)

def Completed (c : Call) (family : Family) (n : Nat) (short : Bool)
    (e : Element) (f : Factory) (le : Bool) (start stop : History) :=
  ∃ z ys, Executed c family n short e f z ∧
    Committed (record n e f) le n z.heap.extra.raw ys start stop

variable {c : Call} {family : Family} {n : Nat} {short : Bool} {e : Element}

theorem room {b : Batch} {z : End State} (ok : Result short b n z) :
    z.heap.extra.raw.length ≤ n := by
  have endState := ok.2.2
  cases short with
  | false =>
    change b.input.size ≤ n ∧ _ at endState
    rw [endState.2.2.2];exact endState.1
  | true =>
    change n < b.input.size ∧ _ at endState
    rw [endState.2.2.2];exact Nat.zero_le _

theorem completed (small : n ≤ 10) (ok : check (c.batch family) short n = true)
    (included : e ∈ family.elements true) (f : Factory) (le : Bool)
    {start : History} (before : Valid start) :
    ∃ stop, Completed c family n short e f le start stop ∧ Valid stop := by
  let b := c.batch family
  have bound : n ≤ 4096 := Nat.le_trans small (by decide)
  rw [check] at ok
  cases runOnce : evaluate (c.batch family) n with
  | none => rw [runOnce] at ok;cases ok
  | some z =>
    rw [runOnce] at ok
    obtain ⟨observed,all⟩ := Bool.and_eq_true_iff.mp ok
    have done : Result short b n z := of_decide_eq_true observed
    have each := (Values.checked_all _ _).mp all e included
    obtain ⟨content,decoded⟩ := Bool.and_eq_true_iff.mp each
    cases norm : normalize e z.heap.extra.raw with
    | none => rw [norm] at decoded;cases decoded
    | some ys =>
      have ran := TypedArrays.Static.sound (ctx:=b.context)
        (ops:=ops b n (TypedStaticValues.reference b) .passthrough)
        (n:=60) (h:=TypedStaticValues.initial b.input) (p:=.start) runOnce
      have sim := TypedStaticStore.compatible (base b n) bound
        (TypedStaticValues.reference b) e .passthrough f
      obtain ⟨last,writes⟩ := TypedStaticStore.commit small (TypedStaticStore.length bound e f)
        (room done) norm le before
      have exec : Executed c family n short e f z :=
        ⟨lookup c family,sim.transport ran,of_decide_eq_true content,done,
          TypedStaticStore.present (base b n) bound done.1.1 e f⟩
      exact ⟨last,⟨z,ys,exec,writes⟩,writes.valid⟩
end JsProof.Test262.TypedStaticCustom
