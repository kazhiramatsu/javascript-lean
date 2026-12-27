import Test262AssignmentDescriptorChange
import ObjectKeys

/-!
For-in has no mutation in these bodies. Require prototypes with no
visible strings, then check every visited pair of own string keys.
Passes are independent of which of these keys is visited first.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AssignmentDescriptor
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State)
open CompoundAccess (constant require_eq)
open JsProof.Test262.Runtime (Lexeme)
open Objects.Compound.Property (Hooks)

def visible (o : Object) : List Key :=
  o.ownKeys.filter fun k =>
    match k with
    | .string _ => (o.own k).any Descriptor.enumerable
    | .symbol _ => false

def clean (h : World) : Nat → Option ObjectId → Bool
  | _,none => true
  | 0,some _ => false
  | n+1,some i => match h.node i with
    | none => false
    | some o => (visible o).isEmpty && clean h n o.prototype

def keys (h : World) (id : ObjectId) : Option (List Key) := do
  let o ← h.node id
  guard (clean h 4 o.prototype)
  return visible o

def compareAt (h : World) (before after : ObjectId) (different : Bool) (k : Key) : Bool :=
  match ObjectBox.read h before k, ObjectBox.read h after k with
  | some a,some b =>
    if different && decide (k = key "value") then decide (a ≠ b) else decide (a = b)
  | _,_ => false

def row (h : World) (before after array : ObjectId) (different : Bool) (j : Key) : Bool :=
  match ObjectBox.read h array j with
  | some (.object d) =>
    match keys h d with
    | some inner => inner.all (compareAt h before after different)
    | none => false
  | _ => false

def outerKeys := [Assign.indexKey 0,Assign.indexKey 1]

def loop (h : World) (before after : ObjectId) (different : Bool) : Option World := do
  let (.object array,t) ← ObjectBox.literalArray h [.object before,.object after] | none
  let outer ← keys t array
  guard (decide (outer = outerKeys))
  guard (outer.all (row t before after array different))
  return t

def Iterated (h : World) (before after : ObjectId) (different : Bool) (t : World) : Prop :=
  ∃ array, ObjectBox.literalArray h [.object before,.object after] = some (.object array,t) ∧
    keys t array = some outerKeys ∧ outerKeys.all (row t before after array different) = true

variable {h t : World} {before after : ObjectId} {different : Bool}

theorem loop_iff : loop h before after different = some t ↔ Iterated h before after different t := by
  unfold loop
  constructor
  · intro ok
    obtain ⟨⟨item,_⟩,arr,tail⟩ := unpack ok
    cases item <;> try cases tail
    obtain ⟨outer,ks,tail⟩ := unpack tail
    obtain ⟨_,eq,tail⟩ := unpack tail
    cases of_decide_eq_true (guarded eq)
    obtain ⟨_,all,done⟩ := unpack tail
    cases done
    exact ⟨_,arr,ks,guarded all⟩
  · rintro ⟨a,arr,ks,all⟩
    refine repack arr (repack ks (repack (require_eq rfl) ?_))
    rw [all]
    rfl

theorem every {α : Type} {xs : List α} {q : α → Bool} (hit : xs.all q = true)
    {x : α} (i : x ∈ xs) : q x = true := by
  induction i with
  | head => rw [List.all_cons,Bool.and_eq_true] at hit; exact hit.1
  | tail _ _ ih => rw [List.all_cons,Bool.and_eq_true] at hit; exact ih hit.2

theorem Iterated.all_pairs (ok : Iterated h before after different t) :
    ∃ array, ObjectBox.literalArray h [.object before,.object after] = some (.object array,t) ∧
      keys t array = some outerKeys ∧ ∀ j ∈ outerKeys, ∃ d inner,
        ObjectBox.read t array j = some (.object d) ∧ keys t d = some inner ∧
        ∀ i ∈ inner, compareAt t before after different i = true := by
  obtain ⟨a,arr,ks,all⟩ := ok
  refine ⟨_,arr,ks,?_⟩
  intro j mem
  have hit := every all mem
  unfold row at hit
  cases read : ObjectBox.read t a j with
  | none => rw [read] at hit;cases hit
  | some item =>
    rw [read] at hit
    cases item with
    | primitive | symbol => cases hit
    | object d =>
      dsimp only at hit
      cases inner : keys t d with
      | none => rw [inner] at hit; cases hit
      | some values =>
        rw [inner] at hit
        exact ⟨_,_,rfl,inner,fun _ m => every hit m⟩

theorem compareAt_pass {k : Key} (ok : compareAt h before after different k = true) :
    ∃ a b, ObjectBox.read h before k = some a ∧ ObjectBox.read h after k = some b ∧
      (if different && decide (k = key "value") then a ≠ b else a = b) := by
  unfold compareAt at ok
  cases first : ObjectBox.read h before k with
  | none => rw [first] at ok; cases ok
  | some a =>
    cases second : ObjectBox.read h after k with
    | none => rw [first,second] at ok; cases ok
    | some b =>
      rw [first,second] at ok
      dsimp only at ok
      refine ⟨_,_,rfl,rfl,?_⟩
      split
      · rename_i test; rw [ite_eq_left test] at ok
        exact of_decide_eq_true ok
      · rename_i test; rw [ite_eq_right test] at ok
        exact of_decide_eq_true ok
end JsProof.Test262.AssignmentDescriptor
