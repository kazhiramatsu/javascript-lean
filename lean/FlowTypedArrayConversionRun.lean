import FlowTypedArrayConversionAction
import FlowTypedArrayVisits
import FlowSeries
import Test262TypedArrayConversionRun

/-! A column traversal has its own live index. Its successful suffix
starts at the exact index left by its prefix, even for duplicate inputs
or constructors whose callback returns early. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
namespace JsProof.Test262.TypedArrayConversionComposition
open TypedArrayConversion
open Objects.DataViews (Bytes zeros)
open ByteConversions (Field Row Column atIndex)
open Values (Datum)
open TypedFill (Same identical)
open Flow.Linear (Code machine expansion effect fetch require require_iff)
open Flow (Runs)
variable {d src dst : Device} {f : Field} {le : Bool} {x y : Datum} {s t h k : Bytes}
open ByteConversions (Table)
open DataViewFlow (Trace)
open TypedArrayFamily (Family Features)
open TypedArrayVisits (visit visit_iff)
variable {p : TypedArrayConversion.Program} {table : Table} {xs ys : Column} {i j : Nat}

def cell (p : TypedArrayConversion.Program) (table : Table) (le : Bool) (f : Field) (x : Datum) :
    Code Nat Unit :=
  .read fun index =>
    fetch (atIndex (table.expected f) index) fun y =>
      require (ByteConversions.row f x y = true) <|
        (Flow.Linear.isolate () (guarded p le f x y)).bind fun _ => .write (index+1) (.done ())

def RowAt (p : TypedArrayConversion.Program) (t : Table) (le : Bool) (f : Field) (i : Nat)
    (x : Datum) : Prop :=
  ∃ y, atIndex (t.expected f) i = some y ∧ Row f x y ∧ Performed le f x y p.action ∧
    (p.action.active f = true → p.claims.all (asserted y) = true)

theorem cell_iff (count : p.claims.length = p.action.count) :
    Runs machine (cell p table le f x) i () j ↔ RowAt p table le f i x ∧ j = i + 1 := by
  rw [cell,Runs.read_iff,Flow.Linear.fetch_runs]
  constructor
  · rintro ⟨y,index,run⟩
    obtain ⟨row,next⟩ := require_iff.mp run
    obtain ⟨⟨⟨⟩,⟨⟩⟩,_,act,move⟩ := Runs.bind_iff.mp next
    have ok := (guarded_iff count).mp (Flow.Linear.isolate_iff.mp act).1
    have eq := (Runs.done_iff.mp (Runs.write_iff.mp move)).2
    exact ⟨⟨y,index,ByteConversions.row_iff.mp row,ok⟩,eq.symm⟩
  · rintro ⟨⟨y,index,row,ok⟩,rfl⟩
    exact ⟨y,index,require_iff.mpr ⟨ByteConversions.row_iff.mpr row,
      Runs.bind_iff.mpr ⟨((),()),_,Flow.Linear.isolate_iff.mpr
        ⟨(guarded_iff count).mpr ok,rfl⟩,.write .done⟩⟩⟩

def column (p : TypedArrayConversion.Program) (t : Table) (le : Bool) (f : Field) :=
  Flow.Series.compile (cell p t le f)

theorem column_iff (count : p.claims.length = p.action.count) :
    Runs machine (column p table le f xs) i () j ↔
    j = i + xs.length ∧ ∀ n value, atIndex xs n = some value → RowAt p table le f (i+n) value := by
  induction xs generalizing i with
  | nil =>
    rw [column,Flow.Series.empty]
    exact ⟨fun eq => ⟨eq.symm,fun _ _ no => by cases no⟩,fun h => h.1.symm⟩
  | cons head rest ih =>
    rw [column,Flow.Series.cons,List.length_cons]
    constructor
    · rintro ⟨_,one,tail⟩
      obtain ⟨first,rfl⟩ := (cell_iff count).mp one
      obtain ⟨len,others⟩ := ih.mp tail
      refine ⟨by rw [len,Nat.succ_add,← Nat.add_succ],?_⟩
      intro n v hit
      cases n with
      | zero => cases hit; exact first
      | succ n => rw [Nat.add_succ,← Nat.succ_add]; exact others _ _ hit
    · rintro ⟨len,all⟩
      refine ⟨i+1,(cell_iff count).mpr ⟨all 0 head rfl,rfl⟩,ih.mpr ⟨?_,?_⟩⟩
      · rw [len,Nat.succ_add,← Nat.add_succ]
      · intro n v hit
        rw [Nat.succ_add,← Nat.add_succ]
        exact all (n+1) v hit

theorem append_iff :
    Trace (column p table le f (xs ++ ys)) i () j ↔
      ∃ mid, Trace (column p table le f xs) i () mid ∧ Trace (column p table le f ys) mid () j :=
  Flow.Series.trace_append

def callback (p : TypedArrayConversion.Program) (t : Table) (le : Bool) (f : Field) : Code Unit Unit :=
  (Flow.Linear.isolate 0 (column p t le f t.values)).bind fun out =>
    require (out.2 = t.values.length) (.done ())

theorem callback_iff (count : p.claims.length = p.action.count) :
    Trace (callback p table le f) () () () ↔ Complete p table f le := by
  rw [Trace,Flow.VM.execution_iff,callback,Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟨⟩,last⟩,⟨⟩,visit,_⟩
    obtain ⟨_,rows⟩ := (column_iff count).mp (Flow.Linear.isolate_iff.mp visit).1
    intro index value hit
    have step := rows index value hit
    rw [Nat.zero_add] at step
    exact step
  · intro ok
    refine ⟨((),table.values.length),(),Flow.Linear.isolate_iff.mpr
      ⟨(column_iff count).mpr ⟨(Nat.zero_add _).symm,?_⟩,rfl⟩,require_iff.mpr ⟨rfl,.done⟩⟩
    intro index value hit
    rw [Nat.zero_add]
    exact ok index value hit

end JsProof.Test262.TypedArrayConversionComposition
