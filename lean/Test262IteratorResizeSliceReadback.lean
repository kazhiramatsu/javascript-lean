import Test262IteratorResizeSliceConvert

/-!
The ToNumbers helper performs Get on every position, including a hole,
converts BigInt values to Number and preserves undefined. Comparison
also requires equality with the expected array's actual length.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorResizeSlice
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element)
open DataViews (zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorResizeCallback (State Memory Plan initial emitted cells concrete)
open IteratorStable (Rule Write Mutation)
open IteratorSearch (Edit argument start update)
open KeyedTable.Read (take text word datum Reader Atom number)
open IteratorResize.Read (nat name width)
open Assign (lengthKey indexKey)
open IteratorResizeCallback (normalize)
open IteratorResizeCallback.Read (same compare items)

def values (h : Memory) (id i : Nat) : List Datum → Bool
  | [] => true
  | x::xs => decide ((Indexed.read h id (indexKey i)).bind normalize = some x) &&
    values h id (i+1) xs

def compareValues (h : Memory) (id : Nat) (xs : List Datum) :=
  decide (Indexed.read h id lengthKey = some (num xs.length)) && values h id 0 xs

def Reads (h : Memory) (id : Nat) (k : Key) (v : V) :=
  Get IteratorSearch.inert h id k (.object id) h.nodes.length (.normal v,h)

inductive Slots (h : Memory) (id : Nat) : Nat → List Datum → Prop where
  | done : Slots h id i []
  | next : Reads h id (indexKey i) v → normalize v = some x →
      Slots h id (i+1) xs → Slots h id i (x::xs)

def Equal (h : Memory) (id : Nat) (xs : List Datum) :=
  Reads h id lengthKey (num xs.length) ∧ Slots h id 0 xs

theorem slots {h : Memory} {id i xs} (ok : values h id i xs = true) :
    Slots h id i xs := by
  induction xs generalizing i with
  | nil => exact .done
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨v,read,numeric⟩ := unpack (of_decide_eq_true head)
    exact .next (Indexed.get_data read _) numeric (ih tail)

theorem compared {h id xs} (ok : compareValues h id xs = true) : Equal h id xs := by
  obtain ⟨len,checked⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨Indexed.get_data (of_decide_eq_true len) _,slots checked⟩

def Input.copy (a : Input) (big : Bool) (h : Memory) (args : List V) :
    Option (Nat × Memory) := do
  let (.normal (.object i),t) ← a.run big h args | none
  guard (decide (t.extra.resized = a.edit.isSome))
  return (i,t)

def Input.Copied (a : Input) (big : Bool) (h : Memory) (args : List V) (i : Nat) (t : Memory) :=
  t.extra.resized = a.edit.isSome ∧ ∃ work,
    ArrayUpdate.Executes (a.ops big) (reset h) (request args) (.normal (.object i),t) work

theorem executed {a : Input} {big h args i t}
    (ok : a.copy big h args = some (i,t)) : a.Copied big h args i t := by
  obtain ⟨⟨reply,u⟩,ran,rest⟩ := unpack ok
  cases reply with
  | normal v =>
    cases v with
    | object j =>
      obtain ⟨_,check,done⟩ := unpack rest
      cases done
      obtain ⟨n,steps,_⟩ := ArrayUpdate.invoke_iff.mp ran
      exact ⟨of_decide_eq_true (guarded check),n,steps⟩
    | _ => cases rest
  | _ => cases rest
end JsProof.Test262.IteratorResizeSlice
