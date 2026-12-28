import Test262TemplateValuesLex

/-!
GetTemplateObject (§13.2.8.4). The raw and cooked arrays are created
without user code running between initialization and freezing. Reserve
the next identity for the raw array. Both arrays retain dense own slots.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemplateValues
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open Objects.Assign (indexKey lengthKey)
open Objects.Integrity (protect protect_holds Holds)

namespace Template
open Objects.Arrays (build slot maxLength lengthDesc)
open Objects (Get Set Calls)

abbrev Parts := List Segment
def contents (raw : Bool) (xs : Parts) :=
  xs.map (fun s => some (if raw then s.spelling else s.value))

def cells (proto : ObjectId) (raw : Bool) (xs : Parts) :=
  build (some proto) xs.length (contents raw xs)

def raw (proto : ObjectId) (xs : Parts) := protect .frozen (cells proto true xs)
def cooked (proto : ObjectId) (xs : Parts) (j : ObjectId) :=
  protect .frozen ((cells proto false xs).put (key "raw") (.data (.object j) false false false))

theorem raw_ne_index {i} (small : i < maxLength) : indexKey i ≠ key "raw" := by
  intro eq
  have good := Objects.Arrays.indexKey_parses small
  rw [eq] at good
  cases good

theorem length (proto : ObjectId) (xs : Parts) (j : ObjectId) :
    (raw proto xs).own lengthKey = some (lengthDesc xs.length false) ∧
    (cooked proto xs j).own lengthKey = some (lengthDesc xs.length false) ∧
    (cooked proto xs j).own (key "raw") = some (.data (.object j) false false false) := by
  refine ⟨rfl,?_,?_⟩
  · rw [cooked,Objects.Integrity.own,Object.own_put_other _ (by decide)]
    rfl
  · rw [cooked,Objects.Integrity.own,Object.own_put]
    rfl

def atIndex : Parts → Nat → Option Segment
  | [],_ => none
  | a::_,0 => some a
  | _::rest,n+1 => atIndex rest n

theorem in_bounds {xs i s} (ok : atIndex xs i = some s) : i < xs.length := by
  induction xs generalizing i with
  | nil => cases ok
  | cons _ xs ih =>
    cases i with
    | zero => exact Nat.succ_pos _
    | succ n => exact Nat.succ_lt_succ (ih ok)

def item (raw : Bool) (xs : Parts) (i : Nat) : Option V := slot (contents raw xs) i

theorem item_iff {raw xs i v} :
    item raw xs i = some v ↔ ∃ s, atIndex xs i = some s ∧ v = (if raw then s.spelling else s.value) := by
  induction xs generalizing i with
  | nil =>
    constructor
    · cases i <;> intro h <;> cases h
    · rintro ⟨_,h,_⟩; cases h
  | cons s ss ih =>
    cases i with
    | zero =>
      constructor
      · intro h; cases h; exact ⟨s,rfl,rfl⟩
      · rintro ⟨x,h,rfl⟩; cases h; rfl
    | succ i => exact ih

theorem cell {xs : Parts} (bounded : xs.length ≤ maxLength) {i} (small : i < maxLength)
    (proto : ObjectId) (raw : Bool) :
    (cells proto raw xs).own (indexKey i) = (item raw xs i).map Descriptor.fresh := by
  have bound : (contents raw xs).length ≤ maxLength := by
    rw [contents,List.length_map]; exact bounded
  exact Objects.Arrays.build_slot _ _ bound small

theorem index {xs : Parts} (bounded : xs.length ≤ maxLength)
    {i s} (found : atIndex xs i = some s) (proto j : ObjectId) :
    (cooked proto xs j).own (indexKey i) = some (.data s.value false true false) ∧
    (raw proto xs).own (indexKey i) = some (.data s.spelling false true false) := by
  have ix := in_bounds found
  have small : i < maxLength := Nat.lt_of_lt_of_le ix bounded
  have text : item false xs i = some s.value := item_iff.mpr ⟨s,found,rfl⟩
  have spelling : item true xs i = some s.spelling := item_iff.mpr ⟨s,found,rfl⟩
  constructor
  · rw [cooked,Objects.Integrity.own,Object.own_put_other _ (raw_ne_index small),cell bounded small,text]
    rfl
  · rw [raw,Objects.Integrity.own,cell bounded small,spelling]
    rfl

variable {S : Type}

def allocate (proto : ObjectId) (xs : Parts) (h : Heap S) : ObjectId × Heap S :=
  let (i,t) := h.allocate (cooked proto xs (h.nodes.length + 1))
  (i,(t.allocate (raw proto xs)).2)

structure Live (h : Heap S) (proto i : ObjectId) (xs : Parts) : Prop where
  template : h.node i = some (cooked proto xs (i+1))
  spelling : h.node (i+1) = some (raw proto xs)

theorem created (h : Heap S) (proto : ObjectId) (xs : Parts) :
    let (i,t) := allocate proto xs h
    h.node i = none ∧ h.node (i+1) = none ∧ Live t proto i xs ∧
      ∀ j o, h.node j = some o → t.node j = some o := by
  let o := cooked proto xs (h.nodes.length+1)
  let w := (h.allocate o).2
  have size : w.nodes.length = h.nodes.length+1 := by
    change (h.nodes ++ [o]).length = _
    rw [List.length_append]
    rfl
  have absent := w.allocate_fresh (raw proto xs)
  have built := w.node_allocate (raw proto xs)
  change w.node w.nodes.length = none at absent
  change (w.allocate _).2.node w.nodes.length = _ at built
  rw [size] at absent built
  refine ⟨h.allocate_fresh o,?_,⟨Heap.allocate_preserves (h.node_allocate o) _,built⟩,?_⟩
  · cases seen : h.node (h.nodes.length+1) with
    | none => rfl
    | some v => exact nomatch absent.symm.trans (Heap.allocate_preserves seen o)
  · exact fun _ _ old => Heap.allocate_preserves (Heap.allocate_preserves old _) _

theorem frozen (proto : ObjectId) (xs : Parts) (j : ObjectId) :
    Holds .frozen (cooked proto xs j) ∧ Holds .frozen (raw proto xs) :=
  ⟨protect_holds ..,protect_holds ..⟩

theorem Live.get {h : Heap S} {proto i xs j s} (live : Live h proto i xs)
    (bounded : xs.length ≤ maxLength) (found : atIndex xs j = some s) (call : Calls S) :
    Get call h i (indexKey j) (.object i) 1 (.normal s.value,h) ∧
    Get call h i (key "raw") (.object i) 1 (.normal (.object (i+1)),h) ∧
    Get call h (i+1) (indexKey j) (.object (i+1)) 1 (.normal s.spelling,h) := by
  have slots := index bounded found proto (i+1)
  exact ⟨⟨_,.own live.template slots.1,.data⟩,
    ⟨_,.own live.template (length proto xs (i+1)).2.2,.data⟩,
    ⟨_,.own live.spelling slots.2,.data⟩⟩

theorem Live.readonly {h : Heap S} {proto i xs j s} (live : Live h proto i xs)
    (bounded : xs.length ≤ maxLength) (found : atIndex xs j = some s) (call : Calls S) (v : V) :
    Set call h i (indexKey j) v (.object i) 1 (.normal false,h) ∧
    Set call h i (key "raw") v (.object i) 1 (.normal false,h) ∧
    Set call h (i+1) (indexKey j) v (.object (i+1)) 1 (.normal false,h) := by
  have slots := index bounded found proto (i+1)
  exact ⟨⟨_,.own live.template slots.1,.readonly⟩,
    ⟨_,.own live.template (length proto xs (i+1)).2.2,.readonly⟩,
    ⟨_,.own live.spelling slots.2,.readonly⟩⟩
end Template

end JsProof.Test262.TemplateValues
