import Test262TypedArrayConversionBody
import ObjectDenseForEach

/-! testTypedArrayConversions selects the passthrough factory once
and visits the numeric constructors in helper order. Each invocation
runs Array.prototype.forEach over the complete dense input column.
The assertion verdict is checked against the result of a performed
operation, including the copies from a differently typed source. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TypedArrayConversion
open Objects
open TypedArrayFamily (Features Family Visits)
open ByteConversions (Field Column Table Row atIndex)
open Values (Datum)

def body (p : Program) (t : Table) (f : Field) : DenseForEach.Body Unit :=
  fun i x _ => do
    let y ← atIndex (t.expected f) i
    if p.action.active f then
      guard (ByteConversions.row f x y && p.claims.all (asserted y))
    return ()

def Complete (p : Program) (t : Table) (f : Field) (little : Bool) : Prop :=
  ∀ i x, atIndex t.values i = some x →
    ∃ y, atIndex (t.expected f) i = some y ∧ Row f x y ∧
      Performed little f x y p.action ∧
      (p.action.active f = true → p.claims.all (asserted y) = true)

structure Verified (p : Program) (t : Table) : Prop where
  valid : ByteConversions.Valid t
  count : p.claims.length = p.action.count
  complete : ∀ f little, Complete p t f little

variable {p : Program} {t : Table} {f : Field} {little : Bool} {xs : Column}

theorem verified_iff (valid : ByteConversions.Valid t) :
    check p = true ↔ Verified p t := by
  rw [check,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨len,good⟩
    refine ⟨valid,len,?_⟩
    intro field order i x seen
    obtain ⟨y,actual,row⟩ := valid.each field seen
    refine ⟨y,actual,row,perform row _ order,?_⟩
    intro _
    rw [assertions row,good]
  · intro ok
    refine ⟨ok.count,?_⟩
    cases start : t.values with
    | nil =>
      have bad := valid.length
      rw [start] at bad;cases bad
    | cons x xs =>
      have first : atIndex t.values 0 = some x := by rw [start];rfl
      obtain ⟨_,_,row,_,active⟩ := ok.complete .uint8 false 0 x first
      exact (assertions row p.claims).symm.trans (active (active_byte _))

theorem Complete.step (ok : Complete p t f little) {i : Nat} {x : Datum}
    (seen : atIndex t.values i = some x) : body p t f i x () = some () := by
  obtain ⟨y,found,row,_,good⟩ := ok i x seen
  rw [body,found]
  dsimp only [Bind.bind,Option.bind]
  cases active : p.action.active f with
  | false => rfl
  | true => rw [ByteConversions.row_iff.mpr row,good active];rfl

theorem Complete.suffix (ok : Complete p t f little) {i : Nat}
    (indices : ∀ j, atIndex t.values (i+j) = atIndex xs j) :
    DenseForEach.Traversed (body p t f) i xs () () := by
  induction xs generalizing i with
  | nil => exact .nil
  | cons x xs ih =>
    have found : atIndex t.values i = some x := indices 0
    refine .cons (ok.step found) (ih ?_)
    intro j
    rw [Nat.succ_add,← Nat.add_succ]
    exact indices (j+1)

def Executed (p : Program) (t : Table) (f : Field) :=
  ArrayCallback.Executes (DenseForEach.ops (body p t f))
    (DenseForEach.heap 0 t.values () true) DenseForEach.request
    ⟨.normal .undef,DenseForEach.heap 56 [] (),DenseForEach.events 0 t.values⟩

theorem Verified.executed (ok : Verified p t) (field : Field) : Executed p t field := by
  have all := (ok.complete field false).suffix (xs := t.values) (i := 0)
    (fun j => by rw [Nat.zero_add])
  have run := all.executed (by rw [ok.valid.length];decide)
  rw [ok.valid.length] at run
  exact run

theorem Verified.harness (ok : Verified p t) (options : Features) (half little : Bool) :
    options.direct = [.passthrough] ∧
    Visits (fun e => ∃ field, e = element field ∧ e.name = field.name ++ "Array" ∧
      Complete p t field little ∧ Executed p t field) (Family.numeric.elements half) := by
  refine ⟨options.only_passthrough,?_⟩
  rw [← constructors half]
  generalize fields half = fs
  induction fs with
  | nil => exact .nil
  | cons field _ later =>
    exact .next ⟨field,rfl,(signature field).1,ok.complete _ _,ok.executed _⟩ later

theorem Verified.counts (ok : Verified p t) (half : Bool) :
    (Family.numeric.elements half).length * (DenseForEach.events 0 t.values).length =
      if half then 560 else 504 := by
  rw [DenseForEach.count,ok.valid.length]
  cases half <;> rfl

end JsProof.Test262.TypedArrayConversion
