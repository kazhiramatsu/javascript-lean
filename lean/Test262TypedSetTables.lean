import Test262TypedSetTablesEntry

/-!
Run a source allocation once for an ordered group. Each destination
has its own fresh storage. Source and target observations include both
byte orders and every selected helper pair.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetTables
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout targetId target bufferId)
open ByteConversions (Column atIndex)
open DataViews (History Admits Update Encoding replay)
open TypedArrayIndex (Snapshot region successive)
open TypedColumn (Writes Normalized normalize lane)
open TypedStaticStore (record Valid)
open TypedArrays.Transfer (Present Runs Copied remote rawOps rawCopy)
open TypedArrays (View Capacity Slots Observe)
open TypedSetGate.Id (typedSrc)
open TypedSetGate (secondary)
open DataViews (Bytes)
open TypedArraySetup (Request)
open KeyedTable.Read (take word text datum Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open Assignments (ascii)
open TypedSetCopy (Pair fresh prefixView merge Contents overlay)
open TypedArrayIndex (Filled exactCell converted)
open TypedArrayResize (format)
open TypedArrays.Transfer (Ops typed_success)
open TypedArrays.Species (big)
def Batch.check (b : Batch) (p : Program) :=
  !b.rows.isEmpty && b.source.support p.policy &&
  b.rows.all (fun r => r.support p.policy b.source) &&
  (p.roster.kinds true).all (fun e => b.source.ready e && b.rows.all (fun r => r.ready e))

def verify (p : Program) := !p.groups.isEmpty && p.groups.all (fun b => b.check p)

inductive Series (s : Source) (e : Element) (f : Factory) (le : Bool) (h : Bytes) :
    List Entry → Prop where
  | done : Series s e f le h []
  | next : Completed s r e f le h dst last →
      Series s e f le h rs → Series s e f le h (r::rs)

def Successful (b : Batch) (e : Element) (f : Factory) :=
  b.rows ≠ [] ∧ ∀ le, ∃ h, b.source.Prepared e f le h ∧ Series b.source e f le h b.rows

inductive RunsAll (e : Element) (f : Factory) : List Batch → Prop where
  | done : RunsAll e f []
  | next : Successful b e f → RunsAll e f bs → RunsAll e f (b::bs)

inductive All (p : Program) (half : Bool) : List Factory → Prop where
  | done : All p half []
  | next : Visits (fun e => RunsAll e f p.groups) (p.roster.kinds half) →
      All p half fs → All p half (f::fs)

structure Passed (p : Program) : Prop where
  nonempty : p.groups ≠ []
  complete : ∀ flags : Features, ∀ half, All p half (p.policy.visits flags)

variable {p : Program} {b : Batch} {flags : Features} {half : Bool}
  {e : Element} {f : Factory}

theorem Roster.supported {r : Roster} (hit : e ∈ r.kinds half) :
    e ∈ r.kinds true := by
  have larger : ∀ k : Family, e ∈ k.elements half → e ∈ k.elements true :=
    fun k seen => (k.admitted _ _).mpr ⟨((k.admitted _ _).mp seen).1,.inl rfl⟩
  cases r with
  | integers => exact hit
  | ordinary => exact larger .numeric hit
  | bigs => exact larger .big hit

theorem successful (ok : b.check p = true) (hit : e ∈ p.roster.kinds half)
    (selected : f ∈ p.policy.visits flags) : Successful b e f := by
  rw [Batch.check,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨live,shape⟩,rows⟩,all⟩ := ok
  have ready := (Values.checked_all _ _).mp all e (Roster.supported hit)
  obtain ⟨src,cells⟩ := Bool.and_eq_true_iff.mp ready
  refine ⟨fun empty => ?_,fun le => ?_⟩
  · rw [empty] at live;cases live
  obtain ⟨h,made⟩ := acquire shape src selected le
  refine ⟨h,made,?_⟩
  generalize b.rows = xs at rows cells ⊢
  induction xs with
  | nil => exact .done
  | cons r rs ih =>
    obtain ⟨support,left⟩ := Bool.and_eq_true_iff.mp rows
    obtain ⟨exactly,right⟩ := Bool.and_eq_true_iff.mp cells
    obtain ⟨_,_,done⟩ := completed made src support exactly selected
    exact .next done (ih left right)

theorem completedAll {groups : List Batch} (ok : groups.all (fun t => t.check p) = true)
    (hit : e ∈ p.roster.kinds half) (selected : f ∈ p.policy.visits flags) :
    RunsAll e f groups := by
  induction groups with
  | nil => exact .done
  | cons b bs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    exact .next (successful ok.1 hit selected) (ih ok.2)

theorem verified (ok : verify p = true) : Passed p := by
  obtain ⟨someRows,checked⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨fun empty => ?_,fun flags half => ?_⟩
  · rw [empty] at someRows;cases someRows
  have all : ∀ fs : List Factory, (∀ f ∈ fs, f ∈ p.policy.visits flags) → All p half fs := by
    intro fs allowed
    induction fs with
    | nil => exact .done
    | cons f fs ih =>
      refine .next (TypedArrayFamily.visits_iff.mpr ?_) (ih fun g hit => allowed g (.tail _ hit))
      exact fun _ seen => completedAll checked seen (allowed f (.head _))
  exact all _ (fun _ hit => hit)

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedSetTables
