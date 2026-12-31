import Test262SmTypedIncludesPoison
import ObjectTypedRelative

/-!
Compute a typed relative index and prove the same result through the existing CheckedAt relation. Every in-bounds result follows the corresponding typed index Get on the actual bytes, for arbitrary heaps and getter hooks.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedRelative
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
open SmTypedAcross (Fits)
open DataViews (Bytes)
open Objects.Iteration
open TypedArrays.Iter (rows Row Trace)
open TypedIterCore (IterKind)
open TypedArrayBrands (Entry resolve)
open SmTypedWalk (Input Checked Backed Created checkInput created input_iff)

open SmTypedMethods (Method Header Rejected Trap Ready snapshot ready trapped poison installed)
open SmTypedPoisonBuffer (trap)

open TypedArrays.Relative (readAt CheckedAt)
open ArraySearch (truncate)

def entry : Entry := ⟨3,.prototype,"at",1,.validate⟩
theorem method : Method entry := ⟨rfl,rfl,rfl⟩

structure Query where
  index : Number
  answer : Datum
  deriving Lean.ToExpr

def ops (a : Snapshot) (read : Calls S) (budget : Nat) : ArraySearch.Ops S :=
  {TypedSearch.indexed a read budget with
    convert := fun h v =>
      match v with
      | .primitive (.number x) => some (.normal (truncate x),h)
      | _ => none}

def respond (xs : Column) (x : Number) : Option Datum :=
  match ArrayRange.index xs.length (truncate x) with
  | none => some .undef
  | some i => atIndex xs i

theorem lookup (stored : TypedSearch.Stored a xs) (small : xs.length ≤ 10)
    (call : Calls S) (h : Heap S) (fuel : Nat) (x : Number) :
    readAt (ops a call fuel) a.record.length h a.record.id (.primitive (.number x)) =
      (respond xs x).map fun v => (.normal (.primitive v),h) := by
  rw [stored.size]
  change ArrayRange.At.lookup (ops a call fuel) h a.record.id xs.length (truncate x) = _
  unfold ArrayRange.At.lookup respond
  cases hit : ArrayRange.index xs.length (truncate x) with
  | none => rfl
  | some i =>
    have lt := ArrayRange.index_lt hit
    obtain ⟨y,cell⟩ := TypedArrayIndex.in_range.mpr lt
    have tag := TypedSearch.key_proof (Nat.lt_of_lt_of_le lt small)
    have valid := tag.valid a.record _ stored.size lt
    have actual := (TypedArrayIndex.present (a:=a) tag.canonical valid h fuel).2.2 call
      (.object a.record.id)
    rw [stored.reads _ _ cell] at actual
    dsimp only
    rw [cell]
    exact actual

def Query.check (xs : Column) (q : Query) := decide (respond xs q.index = some q.answer)

theorem evaluated (stored : TypedSearch.Stored a xs) (small : xs.length ≤ 10)
    (ok : Query.check xs q = true) (call : Calls S) (h : Heap S) (fuel : Nat) :
    CheckedAt (ops a call fuel) a.record.length h a.record.id (.primitive (.number q.index))
      (.normal (.primitive q.answer),h) := by
  apply TypedArrays.Relative.read_iff.mp
  rw [lookup stored small,of_decide_eq_true ok];rfl

theorem upper (far : n ≤ i) (size : xs.length = n) (offset : truncate x = .natural i) :
    respond xs x = some .undef := by
  rw [respond,size,offset,ArrayRange.index]
  rw [ite_eq_right (Nat.not_lt.mpr far)]

theorem negative (offset : truncate x = .negative i) (xs : Column) :
    respond xs x = if i < xs.length then atIndex xs (xs.length-(i+1)) else some .undef := by
  rw [respond,offset,ArrayRange.index]
  by_cases near : i < xs.length
  · rw [ite_eq_left near,ite_eq_left near]
  · rw [ite_eq_right near,ite_eq_right near]

theorem infinitely_large (xs : Column) :
    respond xs .posInfinity = some .undef ∧ respond xs .negInfinity = some .undef :=
  ⟨rfl,rfl⟩

theorem nan_zero (xs : Column) : respond xs .nan = respond xs .posZero := rfl

end JsProof.Test262.SmTypedRelative
