import Test262SmTypedWalkTrace
import ObjectArrayJoinTrace
import Test262SmTypedSortedObserve

/-!
Array.prototype.toString on a pristine dense array reaches join with a comma separator. Entries trigger a nested join. Every integer shown as a decimal has an exact binary64 rendering proof.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedWalk
open Objects
open Values (Number Datum Text)
open GeneratorMeta (flag key num V unpack repack guarded fn hidden ascii)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open TypedArrayStates (target targetId bufferId)
open TypedArrays (Element Witness)
open TypedArrayIndex (Snapshot)
open FunctionNew (Store deny)
open ByteConversions (Column atIndex)
open SmTypedSeries (cell)
open SmTypedDense (blank)
open SmTypedSet (config live)
open SmTypedShell (Ctor roster)
open SmTypedClone (numeric Each each_iff Accepted Holds record)
open SmTypedAcross (source Fits)
open DataViews (Bytes)
open Objects.Iteration
open TypedArrays.Iter (rows Row Trace)
open TypedIterCore (IterKind)

open SmTypedSorted (digits)
def numbers : Input → List Nat
  | .direct n => .replicate n 0
  | .literal xs => xs

theorem numbers_values (a : Input) : (numbers a).map cell = a.values := by
  cases a with
  | direct n =>
    change (List.replicate n 0).map cell = List.replicate n (cell 0)
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ,List.map_cons,ih,List.replicate_succ]
  | literal => rfl

def render : Row → Option Text
  | .single (.number x) => NumberText.render x
  | .pair i (.number x) => do
    let l ← NumberText.render (.ofNat i)
    let r ← NumberText.render x
    pure (ArrayJoin.render [44] 0 [] [l,r])
  | _ => none

def printCell (k : Indexed.Kind) (i n : Nat) : Text :=
  match k with
  | .key => digits i
  | .value => digits n
  | .entry => ArrayJoin.render [44] 0 [] [digits i,digits n]

theorem print_ok (k : Indexed.Kind) (index : i < 256) (value : n < 256) :
    render (TypedArrays.Iter.item i (cell n) k) = some (printCell k i n) := by
  cases k with
  | key => exact SmTypedSorted.render index
  | value => exact SmTypedSorted.render value
  | entry =>
    exact repack (SmTypedSorted.render index) (repack (SmTypedSorted.render value) rfl)

def printable (k : Indexed.Kind) (i : Nat) : List Nat → Bool
  | [] => true
  | n::ns => decide (i < 256) && decide (n < 256) && printable k (i+1) ns

def printed (k : Indexed.Kind) (i : Nat) : List Nat → List Text
  | [] => []
  | n::ns => printCell k i n :: printed k (i+1) ns

inductive Rendered : List Row → List Text → Prop where
  | nil : Rendered [] []
  | cons : render x = some s → Rendered xs ss → Rendered (x::xs) (s::ss)

theorem rendered (ok : printable k i ns = true) :
    Rendered (rows k i (ns.map cell)) (printed k i ns) := by
  induction ns generalizing i with
  | nil => exact .nil
  | cons n ns ih =>
    rw [printable,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at ok
    exact .cons (print_ok k ok.1.1 ok.1.2) (ih ok.2)

def spelling (k : Indexed.Kind) (o : Input) :=
  ArrayJoin.render [44] 0 [] (printed k 0 (numbers o))

def toStringOk (k : Indexed.Kind) (o : Input) (s : Text) :=
  checkInput o && printable k 0 (numbers o) && decide (spelling k o = s)

structure Stringified (k : Indexed.Kind) (o : Input) (s : Text) : Prop where
  input : Checked o
  bounded : printable k 0 (numbers o) = true
  values : Rendered (rows k 0 o.values) (printed k 0 (numbers o))
  joined : spelling k o = s
  same : HarnessSelf.equal (.primitive (.text (spelling k o))) (.primitive (.text s)) = true

theorem stringified_iff : toStringOk k o s = true ↔ Stringified k o s := by
  rw [toStringOk,Bool.and_eq_true,Bool.and_eq_true,input_iff,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨ok,small⟩,rfl⟩
    have values := rendered small
    rw [numbers_values] at values
    refine ⟨ok,small,values,rfl,?_⟩
    exact (HarnessSelf.same_iff _ _).mpr rfl
  · exact fun h => ⟨⟨h.input,h.bounded⟩,h.joined⟩

end JsProof.Test262.SmTypedWalk
