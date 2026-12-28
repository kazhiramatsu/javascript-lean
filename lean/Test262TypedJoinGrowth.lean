import Test262TypedJoinGrowthRead

/-!
A saved loop bound, one effectful separator conversion and fresh Gets
from the resized block. Check both numeric families before quantifying
over all element widths, constructor occurrences and byte orders.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedJoinGrowth
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness View)
open TypedArrayFamily (Family Factory Features)
open TypedArraySetup (factories tracks)
open TypedArrayStates (Layout bufferId targetId)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open TypedArrayIndex (Snapshot)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedSpecies (Input original)
open TypedWindow (Roster roster)
open TypedArrays.Join (Joined)
open ArrayJoin (Plan Visits)
open TypedRange (Indexed Sequence sequence)
open TypedArraySetup (Detached)
open TypedJoin (ReadFrom fold)
open TypedRange (Lookup)
open IteratorResize (Region)
open Resizable (Block)
open ForOf.Resize (scalar load)
open TypedArrayResize (format)

def check (c : Case) : Bool :=
  decide c.shape.well && Strings.allowed c.separator &&
    (decide (fold c.separator 0 [] (c.shape.column false) = some c.expected) &&
     decide (fold c.separator 0 [] (c.shape.column true) = some c.expected))

def Completed (c : Case) (e : Element) (le : Bool) (b : Block) :=
  let w := c.shape.before e
  let a := c.shape.post e le b
  Indexed a.record le b.data (c.shape.column (format e).big) ∧
  a.record.length = c.shape.region.length c.shape.target ∧
  TypedJoinDetach.Executed w a c.separator c.expected

structure Runs (c : Case) (e : Element) (le : Bool) : Prop where
  admissible : c.shape.well
  method : Lookup "join" TypedJoin.method ⟨e,0,c.shape.region.count⟩ (c.shape.before e).capacity
  aligned : (c.shape.region.view e).offset % e.bytes = 0 ∧
    (c.shape.region.view e).Fits (c.shape.size*e.bytes)
  count : (c.shape.before e).length = some c.shape.size
  start : TypedJoinDetach.initial.extra = 0
  converted : Conversion.Exotic.Converts (TypedJoinDetach.coercion c.separator)
    Symbols.Constant.toPrimitive.id TypedJoinDetach.initial (some .string) TypedJoinDetach.source
    (.normal (.primitive (.text c.separator)),TypedJoinDetach.changed)
  finish : TypedJoinDetach.changed.extra = 1
  changed : ∃ b, Resizable.Resize 0 (c.shape.block e) (c.shape.target*e.bytes) true (true,b)
  precise : ∀ b, Resizable.Resize 0 (c.shape.block e) (c.shape.target*e.bytes) true (true,b) →
    Completed c e le b

theorem fits (s : Shape) : s.region.endPos ≤ s.size := by
  rw [Shape.region,Region.endPos]
  dsimp only
  rw [Nat.zero_add]
  cases s.fixed
  · exact Nat.zero_le _
  · exact Nat.le_refl _

theorem run {c : Case} (ok : check c = true) (e : Element) (le : Bool) :
    Runs c e le := by
  obtain ⟨bounds,answers⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨size,sep⟩ := Bool.and_eq_true_iff.mp bounds
  have well := of_decide_eq_true size
  refine ⟨well,TypedJoin.lookup _ _,IteratorResize.construct (fits c.shape) e,
    original _ _,rfl,TypedJoinDetach.single _,rfl,writes well e,?_⟩
  intro b step
  have hit := indexed (le:=le) well step
  refine ⟨hit,measurable _ step.copied.2.2.1,
    TypedJoinDetach.executed (after:=c.shape.post e le b) rfl rfl ?_ sep hit ?_⟩
  · rw [Shape.column,count];exact original _ _
  · cases (format e).big
    · exact of_decide_eq_true (Bool.and_eq_true_iff.mp answers).1
    · exact of_decide_eq_true (Bool.and_eq_true_iff.mp answers).2

def verify (p : Program) := check p.fixed && check p.tracking

def All (c : Case) := ∀ le enabled,
  TypedArrayFamily.Visits (fun e => Runs c e le) (ForOf.Resize.constructors enabled)

def Passed (p : Program) := All p.fixed ∧ All p.tracking

theorem all_runs {c : Case} (ok : check c = true) : All c :=
  fun le _ => TypedArrayFamily.visits_iff.mpr (fun e _ => run ok e le)

theorem verified {p : Program} (ok : verify p = true) : Passed p :=
  ⟨all_runs (Bool.and_eq_true_iff.mp ok).1,all_runs (Bool.and_eq_true_iff.mp ok).2⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedJoinGrowth
