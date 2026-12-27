import Test262KeyedIteratorObserve

/-!
Statements run in order in one store. Standalone var declarations
preserve earlier initialized values. All sameValue operands execute in
source order against the ordinary heap.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedIterator
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Keyed (Cursor Scan Entry)
open KeyedTable (Brand Binding Leaf)
open ObjectBox (World)

def replace (s : State) (data : KeyedTable.State) := {s with data := data}

def declare (s : State) (x : String) :=
  if (ObjectBox.lookup s.data.heap x).isSome then s
  else replace s (KeyedTable.assign s.data .mutableVar x .undef)

def run (s : State) : Command → Option State
  | .regular cmd => do return replace s (← KeyedTable.run s.data cmd)
  | .beginIter x coll view => make s x coll view
  | .declare x => do
    guard (KeyedTable.writable s.data .mutableVar x)
    return declare s x
  | .next x dest => next s x dest
  | .compare x field expected => do
    let v ← observe s.data x field
    let (w,t) ← KeyedTable.value s.data expected
    guard (decide (v = w))
    return replace s t
  | .aliases b v c w => do
    aliases s.data b v c w
    return s
  | .parent b c => do return replace s (← parent s.data b c)

def Step (s z : State) : Command → Prop
  | .regular cmd => ∃ t, KeyedTable.Step s.data t cmd ∧ z = replace s t
  | .beginIter x coll view => Created s x coll view z
  | .declare x => KeyedTable.writable s.data .mutableVar x = true ∧ z = declare s x
  | .next x dest => Resumed s x dest z
  | .compare x field expected => ∃ v t, Observed s.data x field v ∧
      KeyedTable.value s.data expected = some (v,t) ∧ z = replace s t
  | .aliases b v c w => Aliases s.data b v c w ∧ z = s
  | .parent b c => ∃ t, Parent s.data b c t ∧ z = replace s t

theorem step_iff {s z : State} {cmd : Command} :
    run s cmd = some z ↔ Step s z cmd := by
  cases cmd with
  | regular cmd =>
    constructor
    · intro ok
      obtain ⟨_,ran,done⟩ := unpack ok
      cases done
      exact ⟨_,KeyedTable.step_iff.mp ran,rfl⟩
    · rintro ⟨_,ran,rfl⟩; exact repack (KeyedTable.step_iff.mpr ran) rfl
  | beginIter _ _ _ => exact make_iff
  | declare x =>
    constructor
    · intro ok
      obtain ⟨_,can,done⟩ := unpack ok
      cases done;exact ⟨guarded can,rfl⟩
    · rintro ⟨can,rfl⟩; exact repack (x := ()) (by rw [can];rfl) rfl
  | next _ _ => exact next_iff
  | compare x field expected =>
    constructor
    · intro ok
      obtain ⟨_,read,ok⟩ := unpack ok
      obtain ⟨⟨_,_⟩,rhs,ok⟩ := unpack ok
      obtain ⟨_,eq,done⟩ := unpack ok
      cases of_decide_eq_true (guarded eq)
      cases done
      exact ⟨_,_,observe_iff.mp read,rhs,rfl⟩
    · rintro ⟨_,_,read,rhs,rfl⟩
      exact repack (observe_iff.mpr read) (repack rhs
        (repack (x := ()) (by rw [decide_eq_true rfl];rfl) rfl))
  | aliases b v c w =>
    constructor
    · intro ok
      obtain ⟨_,yes,done⟩ := unpack ok
      cases done;exact ⟨aliases_iff.mp yes,rfl⟩
    · rintro ⟨yes,rfl⟩; exact repack (aliases_iff.mpr yes) rfl
  | parent b c =>
    constructor
    · intro ok
      obtain ⟨_,made,done⟩ := unpack ok
      cases done;exact ⟨_,parent_iff.mp made,rfl⟩
    · rintro ⟨_,made,rfl⟩;exact repack (parent_iff.mpr made) rfl
end JsProof.Test262.KeyedIterator
