import Test262TypedSearchNaNRead

/-!
Compare query results once per proposed output column. Each concrete
constructor still proves exact conversion to its selected column.
The choice of IEEE NaN payload and endianness remains universal.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSearchNaN
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (Layout target targetId bufferId)
open TypedArrayIndex (Sample Prepared Snapshot)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts FamilyZero)
open TypedCallback.Read (binding raises simple same finish array nat)
open TypedCtorProto.Read (ending)

open ArraySearch (Method Window Offset)
open TypedArrays.Search (Backing Input SnapshotOf observe run Invoked)
open TypedArrayIndex (Valid Classified route has fetch)
open TypedCtorNew (Made Source)

open TypedSearch (Call Queries)
open DataViews (Encoding History Admits)
open TypedColumn (normalize image Built ready)

def select (b : Batch) (front back : Column) (e : Element) :=
  if b.floating || (TypedArrayResize.format e).floating then front else back

def accepted (b : Batch) (front back : Column) (e : Element) :=
  ready true b.raw e && decide (normalize e b.raw = some (select b front back e))

def groups (b : Batch) (front back : Column) :=
  b.calls.all (Call.check false front) &&
    (b.floating || b.calls.all (Call.check false back)) &&
    (roster b.floating true).all (accepted b front back)

def check (b : Batch) :=
  match normalize .float64 b.raw, normalize .int8 b.raw with
  | some front,some back => groups b front back
  | _,_ => false

def verify (p : Program) := !p.isEmpty && p.all check

structure Checked (b : Batch) (e : Element) (f : Factory) (le : Bool) : Prop where
  views : ∃ actual log, Built true b.raw actual e f le log ∧
    (∃ pick, Admits pick log) ∧
    ∀ pick : Encoding, Admits pick log →
      Queries actual (image true b.raw e f le pick log) false b.calls

inductive Factories (b : Batch) (half le : Bool) : List Factory → Prop where
  | done : Factories b half le []
  | next : Visits (fun e => Checked b e f le) (roster b.floating half) →
      Factories b half le fs → Factories b half le (f::fs)

inductive Sequence (flags : Features) (half le : Bool) : Program → Prop where
  | done : Sequence flags half le []
  | next : Factories b half le flags.factories → Sequence flags half le bs →
      Sequence flags half le (b::bs)

structure Passed (p : Program) : Prop where
  nonempty : p ≠ []
  all : ∀ (flags : Features), flags.immutable = false → ∀ half le, Sequence flags half le p

variable {b : Batch} {flags : Features} {e : Element} {f : Factory} {half le : Bool}

theorem grouped {front back : Column} (ok : groups b front back = true)
    (seen : e ∈ roster b.floating half) :
    ready true b.raw e = true ∧ normalize e b.raw = some (select b front back e) ∧
      b.calls.all (Call.check false (select b front back e)) = true := by
  rw [groups,Bool.and_eq_true,Bool.and_eq_true] at ok
  have out := (Values.checked_all _ _).mp ok.2 e (member seen)
  rw [accepted,Bool.and_eq_true,decide_eq_true_eq] at out
  refine ⟨out.1,out.2,?_⟩
  rw [select]
  split
  · exact ok.1.1
  next no =>
    have integer := ok.1.2
    rw [Bool.or_eq_true] at integer
    exact integer.resolve_left (fun floating => no ((Bool.or_eq_true _ _).mpr (.inl floating)))

theorem checked (ok : check b = true) (seen : e ∈ roster b.floating half)
    (off : flags.immutable = false) (selected : f ∈ flags.factories) (le : Bool) :
    Checked b e f le := by
  rw [check] at ok
  cases floats : normalize .float64 b.raw <;> rw [floats] at ok
  · cases ok
  cases ints : normalize .int8 b.raw <;> rw [ints] at ok
  · cases ok
  obtain ⟨ready,decoded,checks⟩ := grouped ok seen
  obtain ⟨log,done⟩ := TypedColumn.built ready decoded (flags:=flags)
    (fun _ => off) selected le
  refine ⟨_,log,done,⟨_,done.admits⟩,fun pick allowed => ?_⟩
  exact TypedSearch.queries ⟨done.sizeOf pick,fun _ _ hit => done.read allowed hit⟩
    (fun no => by cases no) checks

theorem ordered {fs : List Factory} (ready : ∀ f ∈ fs,
    Visits (fun e => Checked b e f le) (roster b.floating half)) :
    Factories b half le fs := by
  induction fs with
  | nil => exact .done
  | cons f fs ih => exact .next (ready f (.head _)) (ih fun x h => ready x (.tail _ h))

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true] at ok
  have nonempty : p ≠ [] := by
    intro empty
    have yes := ok.1
    rw [empty] at yes;cases yes
  refine ⟨nonempty,fun flags off half le => ?_⟩
  have checks := ok.2
  clear ok nonempty
  induction p with
  | nil => exact .done
  | cons a xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at checks
    refine .next (ordered ?_) (ih checks.2)
    exact fun _ selected => TypedArrayFamily.visits_iff.mpr
      fun _ seen => checked checks.1 seen off selected le

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedSearchNaN
