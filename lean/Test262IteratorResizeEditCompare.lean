import Test262IteratorResizeEditDivision

/-!
ToNumbers performs indexed reads. ReadDataFromBuffer constructs a
new fixed view and visits it through its ordinary typed array iterator.
Both paths normalize BigInt cells before comparing their elements.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorResizeEdit
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element)
open DataViews (zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorResizeCallback (emitted cells concrete atIndex)
open IteratorStable (Rule Write Mutation Setup)
open KeyedTable.Read (take text word datum Reader Atom number)
open IteratorResize.Read (nat name width)
open Assign (lengthKey indexKey)
open IteratorResizeCallback (normalize)
open IteratorResizeCallback.Read (same compare items)
open IteratorRegrow (Views)
open IteratorResize (span)
open IteratorStable (setCell)
open ForOf.Resize (scalar conversion load)
open TypedArrays (SetRead)


open IteratorResize (Row)

def all (s : Buffer) (r : Region) (big : Bool) (i : Nat) : List Datum → Bool
  | [] => true
  | x::xs => decide ((atIndex big r s i).bind normalize = some x) && all s r big (i+1) xs

def equal (s : Buffer) (r : Region) (big : Bool) (xs : List Datum) :=
  decide (cells r s = xs.length) && all s r big 0 xs

inductive Compared (r : Region) (e : Element) (le : Bool) (b : Block) :
    Nat → List Datum → Prop where
  | done : Compared r e le b i []
  | step : concrete r e le b i = some x → normalize x = some d →
      Compared r e le b (i+1) ds → Compared r e le b i (d::ds)

def Equal (r : Region) (e : Element) (le : Bool) (b : Block) (xs : List Datum) :=
  (r.record e b).length.getD 0 = xs.length ∧ Compared r e le b 0 xs

def fixed (n : Nat) : Region := ⟨0,some n⟩
def plan (n : Nat) : IteratorResize.Plan := ⟨fixed n,.value,none⟩

def numbers : List Row → Option (List Datum)
  | [] => some []
  | .item n :: xs => (numbers xs).map (.number (.ofNat n)::·)
  | .pair .. :: _ => none

def gather (s : Buffer) (xs : List Datum) : Bool :=
  match IteratorResize.run (plan s.size) s with
  | some (.complete,final) => decide (numbers final.rev.reverse = some xs)
  | _ => false

structure Gathered (e : Element) (le : Bool) (s : Buffer) (b : Block) (xs : List Datum) : Prop where
  length : Compound.ArithmeticNumber.quotient (.ofNat b.size) (.ofNat e.bytes) = some (.ofNat s.size)
  created : ((fixed s.size).view e).offset % e.bytes = 0 ∧
    ((fixed s.size).view e).Fits (s.size*e.bytes)
  borrowed : IteratorIndexed.invoke IteratorResize.heap true owner
      (IteratorResize.method .value) = some (IteratorResize.iterator .value)
  records : ∃ endState after, IteratorResize.Trace e le (plan s.size) {memory:=s} b
     (IteratorResize.iterator .value).active (.complete,endState) after ∧
     numbers endState.rev.reverse = some xs

variable {s : Buffer} {r : Region} {e : Element} {le : Bool} {b : Block} {xs : List Datum}

theorem compared {i : Nat} (image : Image e le s b)
    (ok : all s r (format e).big i xs = true) : Compared r e le b i xs := by
  induction xs generalizing i with
  | nil => exact .done
  | cons d ds ih =>
    obtain ⟨first,tail⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨x,found,value⟩ := unpack (of_decide_eq_true first)
    rw [← IteratorResizeCallback.projected image] at found
    exact .step found value (ih tail)

theorem matched (image : Image e le s b) (ok : equal s r (format e).big xs = true) :
    Equal r e le b xs := by
  obtain ⟨size,cells⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨(IteratorResizeCallback.length_read image _).trans (of_decide_eq_true size),
    compared image cells⟩

theorem gathered (image : Image e le s b) (ok : gather s xs = true) :
    Gathered e le s b xs := by
  rw [gather] at ok
  cases finished : IteratorResize.run (plan s.size) s with
  | none => rw [finished] at ok;cases ok
  | some z =>
    obtain ⟨out,t⟩ := z
    rw [finished] at ok
    cases out with
    | typeError => cases ok
    | complete =>
      obtain ⟨borrowed,last,trace,_⟩ := IteratorResize.execution image finished
      have bound : (fixed s.size).endPos ≤ s.size := by
        change 0+s.size ≤ s.size
        rw [Nat.zero_add];exact Nat.le_refl _
      exact ⟨count image,IteratorResize.construct bound _,borrowed,t,last,trace,
        of_decide_eq_true ok⟩
end JsProof.Test262.IteratorResizeEdit
