import Test262ArrayNeedleOperands

/-!
Run initializers and assignments left to right, threading the heap.
Writes target an actual array exotic and can extend its length. The
one-element literal branch never treats a Number as an array length.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayNeedle
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum number Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells (State Memory plain literal wrappers)
open IteratorCells.Read (binding value)
open IteratorCells.Id (root source control expected arrayProto arrayCtor objectCtor)
open Assign (lengthKey indexKey)
open ArrayThis (checkedField checked_get)
open ArrayThis.Read (returned)
open ArrayDelete.Read (location)
open ArraySearch (Method Request)
open ArraySearch.Gap (Replayed Accounted)
open ArrayHost (methodName methodRef ops plain_ops)
open ArrayZero (arrayText joinId intrinsic)
open Compound.ArithmeticNumber (quotient)

abbrev Entry := Nat × Operand

def writeAll (l : Locals) : Memory → List Entry → Option Memory
  | h,[] => some h
  | h,(k,x)::xs => do
    let (v,t) ← resolve l h x
    let u ← ArrayDelete.write t source k v
    writeAll l u xs

inductive Updated (l : Locals) : Memory → List Entry → Memory → Prop
  | done : Updated l h [] h
  | write : resolve l h x = some (v,t) → ArrayDelete.Written t source k v u →
      Updated l u xs z → Updated l h ((k,x)::xs) z

def init : Start → Option (Locals × Memory)
  | .literal d => some (.simple,initial.setNode source (literal [some d]))
  | .construct ctx args writes => do
    let (l,h) ← ctx.start
    let (vs,t) ← actuals l h args
    let u ← constructed t source vs
    return (l,← writeAll l u writes)

inductive Initialized : Start → Locals → Memory → Prop
  | literal : Initialized (.literal d) .simple
      (initial.setNode source (IteratorCells.literal [some d]))
  | construct : Context.start ctx = some (l,h) → Evaluated l h args vs t →
      constructed t source vs = some u → Updated l u writes z →
      Initialized (.construct ctx args writes) l z

variable {h t : Memory} {l : Locals} {writes : List Entry} {s : Start}

theorem update_iff : writeAll l h writes = some t ↔ Updated l h writes t := by
  constructor
  · intro ok
    induction writes generalizing h with
    | nil => cases ok;exact .done
    | cons a xs ih =>
      obtain ⟨k,x⟩ := a
      rw [writeAll] at ok
      obtain ⟨⟨_,_⟩,read,rest⟩ := unpack ok
      obtain ⟨_,put,next⟩ := unpack rest
      exact .write read (ArrayDelete.written put) (ih next)
  · intro yes
    induction yes with
    | done => rfl
    | write read put _ ih =>
      rw [writeAll,read]
      dsimp only [Bind.bind,Option.bind]
      obtain ⟨lt,_,_,_,hit,len,wrote,rfl⟩ := put
      rw [ArrayDelete.write,decide_eq_true lt]
      dsimp only [Bind.bind,Option.bind]
      rw [hit]
      dsimp only [Bind.bind,Option.bind]
      rw [len]
      dsimp only
      rw [wrote]
      exact ih

theorem initialize_iff : init s = some (l,h) ↔ Initialized s l h := by
  constructor
  · intro ok
    cases s with
    | literal => cases ok; exact .literal
    | construct c args edits =>
      obtain ⟨⟨_,_⟩,start,rest⟩ := unpack ok
      obtain ⟨⟨_,_⟩,values,rest⟩ := unpack rest
      obtain ⟨_,made,rest⟩ := unpack rest
      obtain ⟨_,finished,done⟩ := unpack rest
      cases done
      exact .construct start (actuals_iff.mp values) made (update_iff.mp finished)
  · intro ok
    cases ok with
    | literal => rfl
    | construct start args made edits =>
      rw [init,start]
      dsimp only [Bind.bind,Option.bind]
      rw [actuals_iff.mpr args]
      dsimp only [Bind.bind,Option.bind]
      rw [made]
      dsimp only [Bind.bind,Option.bind]
      rw [update_iff.mpr edits];rfl

theorem one_element (d : Datum) :
    Arrays.literal (some arrayProto) [some (.primitive d)] = some (literal [some d]) ∧
    Arrays.lengthOf (literal [some d]) = some (1,true) :=
  ⟨rfl,Arrays.build_length _ _ (show 1 ≤ Arrays.maxLength by decide)⟩
end JsProof.Test262.ArrayNeedle
