import Test262RegExpPrototypeForeignDispatch
import ObjectArraySortDecorate
import ObjectAssignOrdinary
import ObjectStringSplitStream
import Test262SymbolData

/-! The Annex B intrinsic set without a non-standard toSource.
String(symbol) describes the well-known symbol. Only the sorted
key lists are observed, so initial property order is immaterial. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpPrototypeSurface
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State)
open PrimitiveHome (key)
open RegExpFlags (Flag)
open RegExpDisplay (Render)
open IntrinsicOwn (Reads)
open RegExpPrototypeForeign

def text (s : Text) : Objects.Value := .primitive (.text s)

def spelling : Key → Text
  | .string s => s
  | .symbol i => SymbolPrototype.descriptive (Symbols.description [] i)

def grade : Objects.Value → Option ArraySort.SortKey
  | .primitive (.text s) => some (.text s)
  | _ => none

def actual := (surface .home).ownKeys.map (fun k => text (spelling k))

open Strings.Splitting.Stream (positions)

def fromComma (s : Text) :=
  (Strings.Splitting.fields s [44] 0 (positions s [44])).take (Strings.Splitting.limit none)

theorem columns (s : Text) :
    Strings.Splitting.Split s (some [44]) (Strings.Splitting.limit none) (fromComma s) :=
  .fields (by decide) (Strings.Splitting.cuts
    (Strings.Splitting.Stream.matched s [44] (by decide)) (by decide) _)

def compareKeys (s : Text) : Bool :=
  match ArraySort.sorted grade actual,ArraySort.sorted grade ((fromComma s).map text) with
  | some xs,some ys => decide (xs = ys)
  | _,_ => false

def chars (left added : Text) : Text :=
  left ++ (if Properties.truthy (.symbol Symbols.Constant.matchAll.id) then added else [])

structure Surface (s : Text) : Prop where
  prototype : start.node Side.home.proto = some (surface .home)
  keys : ∀ op box, (Assign.ordinary op box).keys start Side.home.proto =
    some (.normal (surface .home).ownKeys,start)
  exactKeys : ∀ k, k ∈ (surface .home).ownKeys ↔ ((surface .home).own k).isSome = true
  count : (surface .home).ownKeys.length = 20
  absent : ∀ op, Get op start (Side.home.atId 0) (key "toSource")
    (.object (Side.home.atId 0)) 1 (.normal .undef,start)
  method : (surface .home).own (key "compile") = some (method .home 22)
  matchAll : Properties.truthy (.symbol Symbols.Constant.matchAll.id) = true
  comparison : ∃ result pieces,
    Strings.Splitting.Split s (some [44]) (Strings.Splitting.limit none) pieces ∧
    ArraySort.Ordered grade actual result ∧ ArraySort.Ordered grade (pieces.map text) result

theorem compared (ok : compareKeys s = true) : Surface s := by
  refine ⟨(prototype .home).1,Assign.ordinary_keys (prototype .home).1,
    Object.mem_ownKeys _,rfl,fun _ => get_iff.mpr rfl,rfl,rfl,?_⟩
  unfold compareKeys at ok
  cases ha : ArraySort.sorted grade actual with
  | none => rw [ha] at ok; cases ok
  | some a =>
    cases hb : ArraySort.sorted grade ((fromComma s).map text) with
    | none => rw [ha,hb] at ok; cases ok
    | some b =>
      rw [ha,hb] at ok
      have eq : a = b := of_decide_eq_true ok
      rw [← eq] at hb
      exact ⟨a,fromComma s,columns s,ArraySort.sorted_iff.mp ha,
        ArraySort.sorted_iff.mp hb⟩

end JsProof.Test262.RegExpPrototypeSurface
