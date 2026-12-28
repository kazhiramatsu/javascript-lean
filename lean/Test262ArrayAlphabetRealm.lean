import Test262ArrayAlphabetCompare
import ObjectTag

/-!
The borrowed receiver installs sort, then length. Ordinary object
properties model the data literal and the two conversion functions.
Array literals have the standard array length descriptor.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayAlphabet
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text number Reader)
open IteratorCells (State Memory plain literal Elements)
open IteratorCells.Read (binding value array)
open IteratorCells.Id (root source control expected repeated arrayCtor arrayProto global)
open Assign (lengthKey indexKey)
open ArrayThis.Read (returned bool endLine)
open ArrayPrepare.Read (small raises endRaises)
open Iteration
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open ArrayThis (checkedField checked_get methodId variableSlot)
open ArrayPrepare (functionProto callId rangeProto freshError exception)
open ArrayEdge (pushId push)
open IteratorMutate (setValue assigned)
open Assignments (ascii)

open ArraySort (SortKey Keyer)
open ArrayFlat (Reply Reads)

open IteratorCells.Id (objectCtor)

def indices : Nat → List V → List (Key × Descriptor)
  | _,[] => []
  | i,x::xs => (indexKey i,.fresh x)::indices (i+1) xs

def dataRecord (xs : List V) : Object := {plain with properties:=indices 0 xs}

def rootObject :=
  ({} : Object).put Conversion.toStringKey (.data (.object tagFn) true false true)

def initial (left right : Object) : Memory :=
  let ctor := ArrayAt.fn.put (key "prototype") (.data (.object root) false false false)
  let h := (ArrayBorrow.sorting.setNode root rootObject).setNode objectCtor ctor
  let h := ((h.setNode itemId witness).setNode sorter ArrayAt.fn).setNode tagFn ArrayAt.fn
  (h.setNode leftId left).setNode rightId right

def Program.leftItem (p : Program) : Option Object :=
  if p.record.isSome then some (dataRecord p.left)
  else Arrays.literal (some arrayProto) (p.left.map some)

def Program.objects (p : Program) : Option Memory := do
  let o ← p.leftItem
  let q ← Arrays.literal (some arrayProto) (p.right.map some)
  return initial o q

def sortKey := key "sort"
def method : V := .object methodId
def Written (h : Memory) (k : Key) (v : V) (t : Memory) :=
  Set IteratorCells.invoke h leftId k v (.object leftId) h.nodes.length (.normal true,t)

def install (h : Memory) : Option Nat → Option Memory
  | none => some h
  | some n => do
    guard (checkedField h arrayCtor (key "prototype") (.object arrayProto))
    guard (checkedField h arrayProto sortKey method)
    let t ← setValue h leftId sortKey method
    setValue t leftId lengthKey (num n)

def Installed (h : Memory) (t : Memory) : Option Nat → Prop
  | none => t = h
  | some n => Reads h arrayCtor (key "prototype") (.object arrayProto) ∧
    Reads h arrayProto sortKey method ∧
    ∃ u, Written h sortKey method u ∧ Written u lengthKey (num n) t

theorem installed {h n t} (ok : install h n = some t) : Installed h t n := by
  cases n with
  | none => cases ok;rfl
  | some n =>
    obtain ⟨_,proto,ok⟩ := unpack ok
    obtain ⟨_,impl,ok⟩ := unpack ok
    obtain ⟨u,set,ok⟩ := unpack ok
    exact ⟨checked_get (guarded proto),checked_get (guarded impl),u,assigned set,assigned ok⟩

def tagging : Tagging.Operations State where
  realm := IteratorCells.wrappers
  brands := ⟨fun _ i => decide (i = arrayProto ∨ i = rightId),fun _ _ => .ordinary⟩
  slots _ _ := {}
  get h i k v := Objects.get IteratorCells.invoke h i k v h.nodes.length

def tagKey := key "getClass"
def expectTag := Value.primitive (.text (ascii "[object " ++ ascii "Object" ++ ascii "]"))

def checkTag (h : Memory) : Option Nat → Option Memory
  | none => some h
  | some _ => do
    guard (checkedField h objectCtor (key "prototype") (.object root))
    guard (checkedField h root Conversion.toStringKey (.object tagFn))
    let t ← setValue h leftId tagKey (.object tagFn)
    guard (checkedField t leftId tagKey (.object tagFn))
    let (.normal v,z) ← Tagging.run tagging t (.object leftId) | none
    guard (decide (v = expectTag))
    return z

def Tagged (h z : Memory) : Option Nat → Prop
  | none => z = h
  | some _ => Reads h objectCtor (key "prototype") (.object root) ∧
    Reads h root Conversion.toStringKey (.object tagFn) ∧
    ∃ t, Written h tagKey (.object tagFn) t ∧ Reads t leftId tagKey (.object tagFn) ∧
      Tagging.Describes tagging t (.object leftId) (.normal expectTag,z)

theorem tagged {h n z} (ok : checkTag h n = some z) : Tagged h z n := by
  cases n with
  | none => cases ok;rfl
  | some n =>
    obtain ⟨_,proto,ok⟩ := unpack ok
    obtain ⟨_,method,ok⟩ := unpack ok
    obtain ⟨t,write,ok⟩ := unpack ok
    obtain ⟨_,read,ok⟩ := unpack ok
    obtain ⟨⟨out,_⟩,run,ok⟩ := unpack ok
    cases out with
    | normal v =>
      obtain ⟨_,same,ok⟩ := unpack ok
      cases ok
      have eq := of_decide_eq_true (guarded same)
      subst v
      exact ⟨checked_get (guarded proto),checked_get (guarded method),t,assigned write,
        checked_get (guarded read),Tagging.sound run⟩
    | _ => cases ok
end JsProof.Test262.ArrayAlphabet
