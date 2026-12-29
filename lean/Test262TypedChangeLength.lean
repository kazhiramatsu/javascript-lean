import Test262TypedChangeLengthRead

/-!
The first two calls allocate separate inputs. The second callback
reuses one unchanged source under four successive prototype rewrites.
Its final getter remains installed for the next constructor.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedChangeLength
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column atIndex)
open DataViews (Bytes History Encoding Update Admits replay)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding same raises finish)
open TypedArrays.Replacement (Plan Checked plan)
open TypedColumn (normalize Writes Normalized)
open TypedArrayStates (Layout target targetId bufferId callbackId)
open TypedWith (Image fetches Copied)
open TypedSameType (Independent Stored)
open TypedSpeciesDefault (fresh)
open TypedArrayBrands (Entry resolve enter)
open TypedSpan (Every every)
open TypedCtorNew (Source Made)
open TypedArrays.Order (InOrder)

open TypedChange (Row Action Origin Invoked)
open TypedCallbackLength (Installation ownBase installed parent)
open TypedArrayFamily (address)
open Assign (lengthKey)
open Properties (Fields Applied)
def verify (p : Program) :=
  decide (p.row.origin.source.via = true ∧ p.row.origin.cells.length = 3) && p.row.valid

def Output (r : Row) (e : Element) :=
  let n := r.origin.cells.length
  TypedCtorNew.Access ⟨e,0,some n⟩ (n*e.bytes) .length (num 3) ∧
    (fresh e n).length = some 3 ∧ r.expected.length = 3

structure First (r : Row) (e : Element) (f : Factory) (le : Bool) (n : Nat) : Prop where
  alter : Own r.op e n
  method : Invoked r e f le
  output : Output r e

def Same (r : Row) (e : Element) (le : Bool) :=
  let s := r.origin.source.sample e
  ∃ mem : Bytes, Made r.origin.source e .passthrough le mem ∧
    Image (s.snapshot e .passthrough le mem) r.origin.cells ∧
    (let run := TypedChange.Answer r (s.snapshot e .passthrough le mem)
     run ∧ run)

structure Reuse (r : Row) (e : Element) (le : Bool) (n : Nat) : Prop where
  entry : Invoked r e .passthrough le
  repeated : Same r e le
  short : Redefined r.op n 2
  first : Redefined r.op (n+1) 3
  firstReads : ∀ t, ∃ v, Reads (n+2) 3 5 t v
  long : Redefined r.op (n+2) 5
  last : Redefined r.op (n+3) 3
  lastReads : ∀ t, ∃ v, Reads (n+4) 3 5 t v
  expected : r.expected.length = 3

inductive Sequence (r : Row) (le : Bool) : Nat → List Element → Prop where
  | done : Sequence r le n []
  | next : Reuse r e le n → Sequence r le (n+4) rest → Sequence r le n (e::rest)

theorem serial {r : Row} {le : Bool} {es : List Element}
    (each : ∀ e ∈ es, ∀ n, Reuse r e le n) (start : Nat) : Sequence r le start es := by
  induction es generalizing start with
  | nil => exact .done
  | cons e es ih =>
    exact .next (each e (.head _) start) (ih (fun a hit => each a (.tail _ hit)) _)

structure Passed (p : Program) : Prop where
  original : parent = shared 0
  visits : ∀ flags : Features, flags.immutable = false → ∀ half le,
    Every (fun f => Visits (fun e => First p.row e f le 2 ∧ First p.row e f le 5)
      (Family.numeric.elements half)) flags.factories ∧
    Sequence p.row le 0 (Family.numeric.elements half)

theorem output {r : Row} {e : Element} {f : Factory} {le : Bool}
    (size : r.origin.cells.length = 3) (run : Invoked r e f le) : Output r e := by
  obtain ⟨_,_,_,_,answer⟩ := run
  obtain ⟨log,stored,_⟩ := answer.complete
  have out := stored.size.trans size
  rw [Output,size]
  have result := (TypedCtorNew.lengths ⟨e,0,some 3⟩ (3*e.bytes)).1
  have same : ((Layout.mk e 0 (some 3)).record (.live (3*e.bytes))).length = some 3 :=
    TypedSpeciesDefault.fresh_length e 3
  rw [same] at result
  exact ⟨result,TypedSpeciesDefault.fresh_length e 3,out⟩

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨via,size⟩,valid⟩ := ok
  refine ⟨initially,fun flags off half le => ⟨?_,?_⟩⟩
  · refine every fun f mem => TypedArrayFamily.visits_iff.mpr fun e seen => ?_
    have run := TypedChange.invoke (f:=f) (flags:=flags) valid seen (fun _ => off)
      (by rw [via];exact mem) le
    exact ⟨⟨own _ _ _,run,output size run⟩,⟨own _ _ _,run,output size run⟩⟩
  · refine serial (fun e seen n => ?_) 0
    have run := TypedChange.invoke (f:=.passthrough) (flags:=flags) valid seen (fun _ => off)
      (by rw [via];exact .head _) le
    have out := (output size run).2.2
    refine ⟨run,?_,redefine _ _ _,redefine _ _ _,repeatedly _ _ _,
      redefine _ _ _,redefine _ _ _,repeatedly _ _ _,out⟩
    obtain ⟨_,mem,made,image,answer⟩ := run
    exact ⟨mem,made,image,answer,answer⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedChangeLength
