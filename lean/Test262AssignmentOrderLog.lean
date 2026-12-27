import Test262AssignmentOrderRead

/-!
The observable trace is a fresh dense array. Each push verifies
an empty extensible slot and grows the writable length through the
array definition rule. Comparison reads all values and exact length.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AssignmentOrder
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put lookup)
open JsProof.Test262.Runtime (Lexeme)
open Objects.Compound.Property (Expression Hooks)
open CompoundAccess (require_eq)

def initial : Option World := do
  let (array,h) ← ObjectBox.literalArray ObjectBox.initial []
  return put h "log" array

def push (h : World) (label : Text) : Option World := do
  let .object id ← ObjectBox.lookup h "log" | none
  let o ← h.node id
  let (n,true) ← Arrays.lengthOf o | none
  guard o.extensible
  let k := Assign.indexKey n
  guard (decide (k.arrayIndex = some n))
  let .none ← Objects.search h id k h.nodes.length | none
  let fresh ← Arrays.defineSlot o n true k (.fresh (.primitive (.text label)))
  return h.setNode id fresh

def Pushed (h : World) (label : Text) (t : World) : Prop :=
  ∃ id o n updated, ObjectBox.lookup h "log" = some (.object id) ∧ h.node id = some o ∧
    Arrays.lengthOf o = some (n,true) ∧ o.extensible = true ∧
    (Assign.indexKey n).arrayIndex = some n ∧
    Search h id (Assign.indexKey n) h.nodes.length none ∧
    Arrays.defineSlot o n true (Assign.indexKey n) (.fresh (.primitive (.text label))) = some updated ∧
    t = h.setNode id updated

variable {h t : World} {label : Text}

theorem push_iff : push h label = some t ↔ Pushed h label t := by
  unfold push
  constructor
  · intro ok
    obtain ⟨item,read,ok⟩ := unpack ok
    cases item <;> try cases ok
    obtain ⟨o,node,ok⟩ := unpack ok
    obtain ⟨⟨n,write⟩,length_,ok⟩ := unpack ok
    cases write <;> try cases ok
    obtain ⟨_,ext,ok⟩ := unpack ok
    obtain ⟨_,index,ok⟩ := unpack ok
    obtain ⟨hit,found,ok⟩ := unpack ok
    cases hit <;> try cases ok
    obtain ⟨fresh,step,done⟩ := unpack ok
    cases done
    exact ⟨_,o,n,fresh,read,node,length_,guarded ext,of_decide_eq_true (guarded index),
      search_iff.mpr found,step,rfl⟩
  · rintro ⟨_,_,_,_,read,node,length_,ext,index,found,step,rfl⟩
    refine repack read (repack node (repack length_ ?_))
    rw [ext]
    exact repack (x := ()) rfl (repack (require_eq index) (repack found.run (repack step rfl)))

theorem Pushed.length_and_slot (moved : Pushed h label t) :
    ∃ id o n fresh, h.node id = some o ∧ Arrays.lengthOf o = some (n,true) ∧
      t.node id = some fresh ∧ Arrays.lengthOf fresh = some (n+1,true) ∧
      fresh.own (Assign.indexKey n) = some (.fresh (.primitive (.text label))) := by
  obtain ⟨id,o,n,fresh,_,node,old,_,idx,_,step,rfl⟩ := moved
  have result := Arrays.defined_length step idx old
  rw [Nat.max_eq_right (Nat.le_succ _)] at result
  exact ⟨_,_,_,_,node,old,Heap.node_setNode node _,result,Arrays.defined_slot step⟩

def slots (h : World) (id : ObjectId) : Nat → List Text → Bool
  | _,[] => true
  | n,s::tail =>
    decide (ObjectBox.read h id (Assign.indexKey n) = some (.primitive (.text s))) &&
      slots h id (n+1) tail

def compareLog (h : World) (expected : List Text) : Bool :=
  match ObjectBox.lookup h "log" with
  | some (.object id) =>
    decide (ObjectBox.read h id Assign.lengthKey = some (num expected.length)) &&
      slots h id 0 expected
  | _ => false

inductive Matches (h : World) (id : ObjectId) : Nat → List Text → Prop where
  | nil : Matches h id n []
  | cons : ObjectBox.read h id (Assign.indexKey n) = some (.primitive (.text s)) →
      Matches h id (n+1) tail → Matches h id n (s::tail)

def Compared (h : World) (expected : List Text) : Prop :=
  ∃ id, ObjectBox.lookup h "log" = some (.object id) ∧
    ObjectBox.read h id Assign.lengthKey = some (num expected.length) ∧ Matches h id 0 expected

theorem slots_iff {id n : Nat} {xs : List Text} : slots h id n xs = true ↔ Matches h id n xs := by
  constructor
  · intro ok
    induction xs generalizing n with
    | nil => exact .nil
    | cons s tail ih =>
      rw [slots,Bool.and_eq_true] at ok
      exact .cons (of_decide_eq_true ok.1) (ih ok.2)
  · intro ok
    induction ok with
    | nil => rfl
    | cons head _ ih => rw [slots,decide_eq_true head,ih];rfl

theorem compare_iff {xs : List Text} : compareLog h xs = true ↔ Compared h xs := by
  unfold compareLog
  constructor
  · intro ok
    split at ok
    · rename_i id read
      rw [Bool.and_eq_true] at ok
      exact ⟨_,read,of_decide_eq_true ok.1,slots_iff.mp ok.2⟩
    · cases ok
  · rintro ⟨_,read,size,hit⟩
    rw [read]
    dsimp only
    rw [decide_eq_true size,slots_iff.mpr hit]
    rfl
end JsProof.Test262.AssignmentOrder
