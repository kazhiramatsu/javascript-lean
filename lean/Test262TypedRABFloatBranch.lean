import Test262TypedRABProbeBranch
import Test262IteratorFloat

/-!
Use a direct typed-array intrinsic after each float store. The visit
trace is shared with arithmetic on borrowed methods. Only the internal
typed length determines the window. The physical data projection is
defined solely for valid indices.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABFloat
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayResize (format)
open DataViews (Bytes zeros)
open IteratorResize (owner extent)
open IteratorFloat (Assertion state initial item physical Image Effects Standard)
open ArraySearch (Method Trail)
open KeyedTable.Read (take word datum Reader number)
open TypedArrays.Search (Input Backing Invoked Matched)
open TypedRABCallback (validated)

abbrev Program := IteratorFloat.Program

def input (p : Program) (a : Assertion) (e : Element) (le : Bool) (h : Bytes) : Input Unit :=
  ⟨a.method,item a.needle,fun _ => (state p.size e le h).record.length,
    fun u => (.normal none,u),fun _ k => if k < p.size then physical p e le h k else none⟩

def backing (p : Program) : Backing Unit Unit := ⟨fun _ => p.ops,fun _ => initial,owner⟩

def ResultAt (p : Program) (e : Element) (le : Bool) (h : Bytes) (a : Assertion) :=
  TypedRABProbe.dispatch a.method ⟨0,none⟩ e (extent e p.size h) ∧
  Invoked (backing p) (input p a e le h) ()
    (.normal (.primitive a.expected),())

variable {p : Program} {a : Assertion} {e : Element} {le : Bool} {h : Bytes} {z : Trail Unit}

theorem seen (trace : IteratorFloat.Checked p a e le h z) :
    TypedArrays.Search.SnapshotOf (p.query a) initial ((input p a e le h).read ()) := by
  intro j valid
  have inside := ArraySearch.Window.within (show j < (p.query a).window.count from valid)
  rw [IteratorFloat.captured] at inside
  unfold TypedArrays.Search.observe
  dsimp only [input]
  rw [ite_eq_left inside]
  exact trace.actual j valid

theorem answer (live : 0 < p.size) (trace : IteratorFloat.Checked p a e le h z) :
    ResultAt p e le h a := by
  obtain ⟨index,out,expected⟩ : ∃ i, z.result = .normal i ∧
      ArraySearch.answer a.method i = .primitive a.expected := by
    have eq := trace.answer
    cases eqn : z.result with
    | normal i => rw [eqn] at eq;exact ⟨i,rfl,Objects.Completion.normal.inj eq⟩
    | typeError | throwValue => rw [eqn] at eq;cases eq
  have matched : Matched (p.query a) initial ((input p a e le h).read ()) index :=
    ⟨seen trace,z,trace.traversed,out,trace.heap⟩
  obtain ⟨k,eq⟩ : ∃ k, p.size = k+1 := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt live)
  have len : (input p a e le h).length () = some (k+1) :=
    (IteratorFloat.length ..).trans (congrArg some eq)
  refine ⟨TypedRABProbe.dispatched ..,?_⟩
  rw [← expected]
  refine Invoked.searched (off:=none) len rfl ?_
  rw [← eq]
  exact matched

inductive Performed (p : Program) (e : Element) (le : Bool) (h : Bytes) : List Assertion → Prop
  | done : Performed p e le h []
  | step {a : Assertion} : ResultAt p e le h a → Performed p e le h rest → Performed p e le h (a::rest)

theorem performed {xs} (live : 0 < p.size) (ts : IteratorFloat.Observed p e le h xs) :
    Performed p e le h xs := by
  induction ts with
  | done => exact .done
  | step t _ ih => exact .step (answer live t) ih
end JsProof.Test262.TypedRABFloat
