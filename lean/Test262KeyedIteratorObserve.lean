import Test262KeyedIteratorNext

/-!
All observed properties use ordinary heap lookup, including array
indices and length. An exhausted value cannot be indexed. A parent
assertion constructs the receiver first and queries its actual prototype.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedIterator
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Keyed (Cursor Scan Entry)
open KeyedTable (Brand Binding Leaf)
open ObjectBox (World)

def sub : Field → Option Key
  | .first => some (Assign.indexKey 0)
  | .second => some (Assign.indexKey 1)
  | .length => some Assign.lengthKey
  | _ => none

def mainKey (k : Field) := match k with
  | .done => key "done"
  | _ => key "value"

def inspect (h : World) (v : V) : Option Key → Option V
  | none => some v
  | some k => do
    let .object i := v | none
    ObjectBox.read h i k

def Inspected (h : World) (v w : V) : Option Key → Prop
  | none => v = w
  | some k => ∃ i, v = .object i ∧ ClassBoxed.Data h i k w

def observe (s : KeyedTable.State) (x : String) (field : Field) : Option V := do
  let i ← KeyedTable.bound s x
  let v ← ObjectBox.read s.heap i (mainKey field)
  inspect s.heap v (sub field)

def Observed (s : KeyedTable.State) (x : String) (field : Field) (w : V) :=
  ∃ i v, ObjectBox.lookup s.heap x = some (.object i) ∧
    ClassBoxed.Data s.heap i (mainKey field) v ∧ Inspected s.heap v w (sub field)

def aliases (s : KeyedTable.State) (b : Brand) (v : View) (c : Brand) (w : View) : Option Unit := do
  let .object i ← ObjectBox.read s.heap (KeyedTable.proto b) (key v.label) | none
  KeyedTable.verifyRead s.heap (KeyedTable.proto c) (key w.label) (.object i)

def Aliases (s : KeyedTable.State) (b : Brand) (v : View) (c : Brand) (w : View) :=
  ∃ i, ClassBoxed.Data s.heap (KeyedTable.proto b) (key v.label) (.object i) ∧
    ClassBoxed.Data s.heap (KeyedTable.proto c) (key w.label) (.object i)

def parent (s : KeyedTable.State) (b c : Brand) : Option KeyedTable.State := do
  let (.object i,t) ← KeyedTable.construct s (.direct b) .omit | none
  let (.normal (.object p),h) ← Lineage.objectGet ObjectBox.realm t.heap (.object i) | none
  KeyedTable.verifyRead h (KeyedTable.ctor c) (key "prototype") (.object p)
  return {t with heap := h}

def Parent (s : KeyedTable.State) (b c : Brand) (z : KeyedTable.State) :=
  ∃ i t p h, KeyedTable.Constructed s (.direct b) .omit (.object i) t ∧
    Lineage.objectGet ObjectBox.realm t.heap (.object i) = some (.normal (.object p),h) ∧
    ClassBoxed.Data h (KeyedTable.ctor c) (key "prototype") (.object p) ∧
    z = {t with heap := h}

variable {s t : KeyedTable.State} {h : World} {a d : V} {k : Option Key}
  {x : String} {field : Field} {b c : Brand} {v w : View}

theorem inspect_iff : inspect h a k = some d ↔ Inspected h a d k := by
  cases k with
  | none => exact (Option.some.injEq _ _).to_iff
  | some key =>
    constructor
    · intro ok
      cases a with
      | object i => exact ⟨_,rfl,ClassBoxed.data_iff.mp ok⟩
      | _ => cases ok
    · rintro ⟨_,rfl,ok⟩; exact ok.1

theorem observe_iff : observe s x field = some d ↔ Observed s x field d := by
  constructor
  · intro ok
    obtain ⟨_,bound,ok⟩ := unpack ok
    obtain ⟨_,read,ok⟩ := unpack ok
    exact ⟨_,_,KeyedTable.bound_iff.mp bound,ClassBoxed.data_iff.mp read,inspect_iff.mp ok⟩
  · rintro ⟨_,_,bound,read,ok⟩
    exact repack (KeyedTable.bound_iff.mpr bound) (repack read.1 (inspect_iff.mpr ok))

theorem aliases_iff : aliases s b v c w = some () ↔ Aliases s b v c w := by
  constructor
  · intro ok
    obtain ⟨val,first,second⟩ := unpack ok
    cases val with
    | object _ => exact ⟨_,ClassBoxed.data_iff.mp first,KeyedTable.verify_iff.mp second⟩
    | _ => cases second
  · rintro ⟨_,first,second⟩
    exact repack first.1 (KeyedTable.verify_iff.mpr second)

theorem parent_iff : parent s b c = some t ↔ Parent s b c t := by
  constructor
  · intro ok
    obtain ⟨⟨val,_⟩,made,ok⟩ := unpack ok
    cases val with
    | object i =>
      obtain ⟨⟨out,_⟩,get,ok⟩ := unpack ok
      cases out with
      | normal v =>
        cases v with
        | object p =>
          obtain ⟨_,r,done⟩ := unpack ok
          cases done
          exact ⟨_,_,_,_,KeyedTable.construct_iff.mp made,get,KeyedTable.verify_iff.mp r,rfl⟩
        | _ => cases ok
      | _ => cases ok
    | _ => cases ok
  · rintro ⟨_,_,_,_,made,get,r,rfl⟩
    exact repack (KeyedTable.construct_iff.mpr made)
      (repack get (repack (KeyedTable.verify_iff.mpr r) rfl))
end JsProof.Test262.KeyedIterator
