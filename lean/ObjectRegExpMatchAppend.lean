import ObjectArrayWrite
import ObjectArrayCreate

/-! A fresh global match array receives a new string data property
without using [[Set]] or looking up an inherited indexed setter. The
ordinary array definition extends its own writable length in one step. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpMatches
open Values (Text)
open Assign (lengthKey indexKey)
open Arrays (lengthDesc maxLength)
variable {S : Type} {h t : Heap S} {array : ObjectId} {s : Text}

def append (h : Heap S) (array n : Nat) (s : Text) : Option (Heap S) := do
  let o ← h.node array
  if n < maxLength ∧ o.own lengthKey = some (lengthDesc n true) ∧
      o.own (indexKey n) = none ∧ o.extensible = true then
    let (ok,p) := Arrays.writeElement o n true (indexKey n) (.primitive (.text s))
    if ok then return h.setNode array p else none
  else none

structure Appended (h : Heap S) (array n : Nat) (s : Text) (t : Heap S) : Prop where
  room : n < maxLength
  update : ∃ o p, h.node array = some o ∧ o.own lengthKey = some (lengthDesc n true) ∧
    o.own (indexKey n) = none ∧ o.extensible = true ∧
    Arrays.writeElement o n true (indexKey n) (.primitive (.text s)) = (true,p) ∧
    t = h.setNode array p ∧ t.node array = some p ∧
    Arrays.lengthOf p = some (n+1,true) ∧
    p.own (indexKey n) = some (.fresh (.primitive (.text s))) ∧
    ∀ k, k ≠ indexKey n → k ≠ lengthKey → p.own k = o.own k
  others : ∀ i, i ≠ array → t.node i = h.node i
  state : t.extra = h.extra

theorem append_iff : append h array n s = some t ↔ Appended h array n s t := by
  constructor
  · intro ok
    rw [append] at ok
    obtain ⟨o,existsNode,done⟩ := Assign.bind_some_iff.mp ok
    split at done
    next allowed =>
      obtain ⟨small,size,vacant,extensible⟩ := allowed
      have defn : o.replacement (indexKey n) (.primitive (.text s)) =
          some (.fresh (.primitive (.text s))) := by
        rw [Object.replacement,vacant,extensible];rfl
      have write := Arrays.write_extend (Arrays.indexKey_parses small) (Nat.le_refl n) defn
      rw [write] at done
      cases done
      refine ⟨small,⟨o,_,existsNode,size,vacant,extensible,write,rfl,
        Heap.node_setNode existsNode _,Arrays.length_read _ true small,?_,?_⟩,
        fun _ ne => Heap.node_setNode_other h ne _,rfl⟩
      · rw [Arrays.write_readback write,defn]
      · exact fun _ ne other => Arrays.write_frame ne other write
    next => cases done
  · intro proof
    obtain ⟨o,p,hit,size,vacant,extensible,write,eq,_⟩ := proof.update
    rw [append,hit]
    dsimp only [Bind.bind,Option.bind]
    rw [ite_eq_left ⟨proof.room,size,vacant,extensible⟩,write,eq]
    rfl

def allocate (proto : ObjectId) (h : Heap S) :=
  h.allocate (Arrays.build (some proto) 0 [])

theorem fresh (proto : ObjectId) (h : Heap S) :
    (allocate proto h).2.node (allocate proto h).1 = some (Arrays.build (some proto) 0 []) ∧
    (allocate proto h).1 = h.nodes.length ∧ (allocate proto h).2.extra = h.extra :=
  ⟨Heap.node_allocate h _,rfl,rfl⟩

end JsProof.Objects.RegExpMatches
