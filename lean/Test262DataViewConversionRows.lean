import ObjectDenseForEach
import Test262DataViewConversionStore

/-! Exact aligned access to the helper arrays. A successful callback
returns normally on every branch. If BigInt(value) throws, the pinned
assert.throws catches the expected exception before any store occurs.
The callback cursor advances even on these early return branches. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.DataViewConversion
open Objects DataViews
open Values (Datum)
open ByteConversions (Table Column atIndex cast)

def body (p : Program) (s : Site) (t : Table) : DenseForEach.Body Bytes :=
  fun i x mem => do
    match p.mode with
    | .numeric field => do
      let expected ← atIndex (t.expected field) i
      let value ← ByteConversions.number x
      commit p s (ByteConversions.input field value) expected mem
    | .big missing fractional => do
      match ← cast x with
      | .error .typeError => if missing then some mem else none
      | .error .rangeError => if fractional then some mem else none
      | .ok n => commit p s (.primitive (.big n)) (.big n) mem
      | .error (.thrown _) => none

inductive Tested (p : Program) (s : Site) (t : Table) (i : Nat) :
    Datum → Bytes → Bytes → Prop where
  | numeric : p.mode = .numeric f → atIndex (t.expected f) i = some expected →
      DataViewRange.valuePlan s.world.scope (.primitive x) f.format.big =
        some (.result (.ok value)) →
      Stored p s value expected mem next → Tested p s t i x mem next
  | missing : p.mode = .big true true → cast .undef = some (.error .typeError) →
      Tested p s t i .undef mem mem
  | fractional : p.mode = .big true true → x ≠ .undef → NumberOps.isInteger x = false →
      cast x = some (.error .rangeError) → Tested p s t i x mem mem
  | integral : p.mode = .big true true → NumberOps.Exact x z → cast x = some (.ok z) →
      DataViewRange.valuePlan s.world.scope (.primitive (.big z)) Format.bigInt64.big =
        some (.result (.ok (.primitive (.big z)))) →
      Stored p s (.primitive (.big z)) (.big z) mem next → Tested p s t i x mem next

inductive Walk (p : Program) (s : Site) (t : Table) :
    Nat → Column → Bytes → Bytes → Prop where
  | nil : Walk p s t i [] mem mem
  | cons : atIndex t.values i = some x → body p s t i x mem = some next →
      Tested p s t i x mem next → Walk p s t (i+1) xs next final →
      Walk p s t i (x :: xs) mem final

variable {p : Program} {s : Site} {t : Table} {xs : Column} {x : Datum}
    {i : Nat} {mem next final : Bytes}

theorem index_member (seen : atIndex xs i = some x) : x ∈ xs := by
  induction xs generalizing i with
  | nil => cases seen
  | cons _ _ ih =>
    cases i with
    | zero => cases seen;exact .head _
    | succ => exact .tail _ (ih seen)

theorem Ready.each (ok : Ready p s) (valid : ByteConversions.Valid t)
    (found : atIndex t.values i = some x) (mem : Bytes) :
    ∃ next, body p s t i x mem = some next ∧ Tested p s t i x mem next := by
  have allowed := ok.admitted
  cases mode : p.mode with
  | numeric field =>
    rw [mode,Mode.allowed] at allowed
    obtain ⟨y,atY,n,input,encoded⟩ := valid.each field found
    have convert := number_value (of_decide_eq_true allowed) input s.world.scope
    have result : ByteConversions.Encoded p.mode.format (ByteConversions.input field n) y := by
      rw [mode];exact encoded
    obtain ⟨after,run,effect⟩ := ok.writes result mem
    refine ⟨after,?_,.numeric mode atY convert effect⟩
    rw [body,mode]
    dsimp only [Bind.bind,Option.bind]
    rw [atY,input];exact run
  | big missing fractional =>
    rw [mode,Mode.allowed,Bool.and_eq_true] at allowed
    obtain ⟨rfl,rfl⟩ := allowed
    rcases (valid.bigInt64 x (index_member found)).branches with
      ⟨rfl,err⟩ | ⟨present,no,err⟩ | ⟨z,exactValue,reply,encoded⟩
    · refine ⟨mem,?_,.missing mode err⟩
      rw [body,mode,err];rfl
    · refine ⟨mem,?_,.fractional mode present no err⟩
      rw [body,mode,err];rfl
    · have result : ByteConversions.Encoded p.mode.format (.primitive (.big z)) (.big z) := by
        rw [mode];exact encoded
      obtain ⟨after,run,effect⟩ := ok.writes result mem
      refine ⟨after,?_,.integral mode exactValue reply (big_value z _) effect⟩
      rw [body,mode,reply];exact run

theorem Ready.suffix (ok : Ready p s) (valid : ByteConversions.Valid t)
    (rest : ∀ j, atIndex t.values (i+j) = atIndex xs j) (mem : Bytes) :
    ∃ final, Walk p s t i xs mem final := by
  induction xs generalizing i mem with
  | nil => exact ⟨mem,.nil⟩
  | cons x xs ih =>
    have found : atIndex t.values i = some x := rest 0
    obtain ⟨after,step,checked⟩ := ok.each valid found mem
    have later : ∀ j, atIndex t.values (i+1+j) = atIndex xs j := by
      intro j
      rw [Nat.succ_add,← Nat.add_succ]
      exact rest (j+1)
    obtain ⟨last,trace⟩ := ih later after
    exact ⟨last,.cons found step checked trace⟩

theorem Ready.all (ok : Ready p s) (valid : ByteConversions.Valid t) (mem : Bytes) :
    ∃ final, Walk p s t 0 t.values mem final :=
  ok.suffix valid (fun j => by rw [Nat.zero_add]) mem

theorem Walk.traversed (ok : Walk p s t i xs mem final) :
    DenseForEach.Traversed (body p s t) i xs mem final := by
  induction ok with
  | nil => exact .nil
  | cons _ step _ _ ih => exact .cons step ih

theorem Walk.executed (ok : Walk p s t 0 t.values mem final)
    (valid : ByteConversions.Valid t) :
    ArrayCallback.Executes (DenseForEach.ops (body p s t))
      (DenseForEach.heap 0 t.values mem true) DenseForEach.request
      ⟨.normal .undef,DenseForEach.heap t.values.length [] final,DenseForEach.events 0 t.values⟩ :=
  ok.traversed.executed (by rw [valid.length];decide)

end JsProof.Test262.DataViewConversion
