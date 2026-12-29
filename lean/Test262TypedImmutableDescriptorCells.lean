import Test262TypedImmutableDescriptorSyntax
import Test262CompoundNumbers

/-!
Small positive exact integer cells. Check the actual Number and BigInt
string parsers and decimal output, both arithmetic branches used by
propertyHelper, and every storage format. Binary64 and arbitrary integer
subtraction each produce a distinct proposed replacement.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedImmutableDescriptor
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Immutable (Protection World)
open TypedArrayFamily (Family Features Visits)
open TypedArrayIndex (Snapshot Valid Classified)
open TypedArrayWrite (fromHeap fromView)
open ByteConversions (Column atIndex)
open ForOf.Resize (scalar)
open TypedImmutableGate (full Prepared Converted build prepare)
open Assign (indexKey)
open KeyedTable.Read (take text Reader)
open TypedCallback.Read (binding finish)
open TypedImmutableGate.Read (construct compare onlyImmutable)

open Compound.ArithmeticNumber (run)
open TypedArrayIndex (exactCell)
open TypedArrayResize (format)
set_option exponentiation.threshold 4096

def Cell.check (c : Cell) :=
  let i := c.number
  let n := Number.ofNat i
  decide (c.flags = ⟨false,true,false⟩ ∧ 0 < i ∧ i < 128 ∧
    NumericText.toNumber c.raw = some n ∧
    BigIntConversion.toBigInt (.primitive (.text c.raw)) = some (.value (.ofNat i)) ∧
    NumberText.render n = some c.expected ∧
    BigIntRadix.render 10 (.ofNat i) = c.expected ∧
    ByteConversions.integer (.number n) = some (.ofNat i) ∧
    run n (.ofNat 1) .sub = some (.ofNat (i-1)) ∧ n ≠ .ofNat (i-1) ∧
    Int.ofNat i - 1 = Int.ofNat (i-1) ∧ Int.ofNat i ≠ Int.ofNat (i-1))
  && (Family.all.elements true).all (fun e => exactCell e (scalar e i))

def verify (p : Program) := p.left.check && p.right.check

def Written (c : Cell) (e : Element) : Prop :=
  match scalar e c.number with
  | .number n => NumberText.render n = some c.expected
  | .big z => BigIntRadix.Spells 10 z c.expected
  | _ => False

def Smaller (old proposed : Datum) : Prop :=
  old ≠ proposed ∧ match old,proposed with
  | .number n,.number m =>
    (∃ i, 0 < i ∧ NumberOps.Exact (.number n) (.ofNat i)) ∧ run n (.ofNat 1) .sub = some m
  | .big n,.big m => 0 < n ∧ n - 1 = m
  | _,_ => False

structure Good (c : Cell) (e : Element) : Prop where
  expected : c.flags = ⟨false,true,false⟩
  castBig : BigIntConversion.Converted (.primitive (.text c.raw)) (.value (.ofNat c.number))
  castSmall : TypedArrayWrite.scalar false (.text c.raw) =
    some (.normal (.number (.ofNat c.number)))
  prints : Written c e
  smaller : Smaller (scalar e c.number) (scalar e (c.number-1))
  encoded : exactCell e (scalar e c.number) = true

theorem good {c : Cell} (ok : c.check = true) (e : Element) : Good c e := by
  rw [Cell.check,Bool.and_eq_true,decide_eq_true_eq,Values.checked_all] at ok
  obtain ⟨⟨attr,pos,_,num,big,printN,printB,intN,subN,neN,subB,neB⟩,encoded⟩ := ok
  refine ⟨attr,BigIntConversion.conversion_iff.mp big,?_,?_,?_,
    encoded _ ((Family.admitted ..).mpr ⟨rfl,.inl rfl⟩)⟩
  · rw [TypedArrayWrite.scalar,num];rfl
  · unfold Written scalar
    cases (format e).big
    · exact printN
    · exact (BigIntRadix.render_iff (show BigIntRadix.Valid 10 by unfold BigIntRadix.Valid;decide)).mp printB
  · unfold scalar
    cases (format e).big
    · exact ⟨fun eq => neN (Datum.number.inj eq),
        ⟨_,pos,ByteConversions.integer_iff.mp intN⟩,subN⟩
    · exact ⟨fun eq => neB (Datum.big.inj eq),Int.ofNat_lt.mpr pos,subB⟩

theorem ready {p : Program} (ok : verify p = true) (e : Element) :
    Converted e p.arguments (p.cells e) ∧ (p.cells e).all (exactCell e) = true := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  have x := good a e
  have y := good b e
  refine ⟨.cons (fun _ => x.castBig) (fun _ => x.castSmall)
    (.cons (fun _ => y.castBig) (fun _ => y.castSmall) .nil),?_⟩
  unfold Program.cells
  rw [List.all_cons,List.all_cons,x.encoded,y.encoded]
  rfl
end JsProof.Test262.TypedImmutableDescriptor
