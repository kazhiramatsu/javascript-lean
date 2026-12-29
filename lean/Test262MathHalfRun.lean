import Test262MathHalfLane
import ObjectDenseForEach

/-!
Run Array.prototype.forEach on the supplied table through the dense callback machine. Record each indexed read and the actual input used in the diagnostic. The external log is maintained in reverse visitation order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathHalf
open JsProof.Values JsProof.Objects
open DataViews (SmallFloat)
open ByteConversions (Table Column Field Row atIndex)

structure Program where
  format : SmallFloat
  expected : Field
  label : Text
  deriving Repr, Lean.ToExpr

def approved (p : Program) := decide (p.expected = field p.format)

structure Observation where
  index : Nat
  input : Datum
  expected : Datum
  message : Text

def body (p : Program) (t : Table) (display : Datum → Text) : DenseForEach.Body (List Observation) :=
  fun i x acc => do
    let y ← atIndex (t.expected p.expected) i
    guard (agrees p.format x y)
    return ⟨i,x,y,p.label ++ display x⟩ :: acc

inductive Visits (p : Program) (t : Table) (display : Datum → Text) :
    Nat → Column → List Observation → List Observation → Prop
  | nil : Visits p t display i [] acc acc
  | cons : atIndex t.values i = some v → atIndex (t.expected p.expected) i = some y →
      Checked p.format v y → body p t display i v acc = some (⟨i,v,y,p.label ++ display v⟩::acc) →
      Visits p t display (i+1) vs (⟨i,v,y,p.label ++ display v⟩::acc) final →
      Visits p t display i (v::vs) acc final

theorem Visits.traversed (seen : Visits p t display i xs acc final) :
    DenseForEach.Traversed (body p t display) i xs acc final := by
  induction seen with
  | nil => exact .nil
  | cons _ _ _ did _ ih => exact .cons did ih

theorem Visits.count (seen : Visits p t display i xs acc final) :
    final.length = acc.length + xs.length := by
  induction seen with
  | nil => rfl
  | cons _ _ _ _ _ ih =>
    rw [ih,List.length_cons,List.length_cons,Nat.succ_add,Nat.add_succ]

theorem visit (valid : ByteConversions.Valid t) (same : p.expected = field p.format)
    (display : Datum → Text) (acc : List Observation)
    (indices : ∀ j, atIndex t.values (i+j) = atIndex xs j) :
    ∃ final, Visits p t display i xs acc final := by
  induction xs generalizing i acc with
  | nil => exact ⟨acc,.nil⟩
  | cons v vs ih =>
    have found : atIndex t.values i = some v := indices 0
    obtain ⟨y,actual,row⟩ := valid.each p.expected found
    rw [same] at row
    let acc' := (⟨i,v,y,p.label ++ display v⟩:Observation)::acc
    obtain ⟨final,tail⟩ := ih (i:=i+1) acc' (fun j => by
      rw [Nat.succ_add,← Nat.add_succ]
      exact indices (j+1))
    refine ⟨final,.cons found actual (checked p.format row) ?_ tail⟩
    rw [body,actual]
    dsimp only [Bind.bind,Option.bind]
    rw [agrees_of_row p.format row]
    rfl

def Executed (p : Program) (t : Table) (display : Datum → Text) (final : List Observation) :=
  ArrayCallback.Executes (DenseForEach.ops (body p t display))
    (DenseForEach.heap 0 t.values [] true) DenseForEach.request
    ⟨.normal .undef,DenseForEach.heap 56 [] final,DenseForEach.events 0 t.values⟩

structure Runs (p : Program) (t : Table) : Prop where
  valid : ByteConversions.Valid t
  same : p.expected = field p.format
  callbacks : ∀ display, ∃ final, Visits p t display 0 t.values [] final ∧
    final.length = 56 ∧ Executed p t display final
  every : ∀ i x, atIndex t.values i = some x →
    ∃ y, atIndex (t.expected p.expected) i = some y ∧ Checked p.format x y

theorem approved_iff (valid : ByteConversions.Valid t) : approved p = true ↔ Runs p t := by
  rw [approved,decide_eq_true_eq]
  refine ⟨fun same => ⟨valid,same,?_,?_⟩,fun ok => ok.same⟩
  · intro display
    obtain ⟨final,seen⟩ := visit (p:=p) (i:=0) (xs:=t.values) valid same display []
      (fun _ => by rw [Nat.zero_add])
    have run := seen.traversed.executed (by rw [valid.length]; decide)
    have total := seen.count
    rw [valid.length] at run
    rw [List.length_nil,Nat.zero_add,valid.length] at total
    exact ⟨final,seen,total,run⟩
  · intro i x found
    obtain ⟨y,actual,row⟩ := valid.each p.expected found
    rw [same] at row
    exact ⟨y,actual,checked p.format row⟩

end JsProof.Test262.MathHalf
