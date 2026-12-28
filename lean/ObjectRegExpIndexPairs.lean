import ObjectRegExpEntry

/-! ECMA-262 (2025) §§22.2.7.6–8. Every present pair is a new
two-element Array. An unmatched capture is represented by an own data
property whose value is undefined. This rule has no named groups. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpIndices
open Values (Text)
open Assign (lengthKey indexKey)

structure Span where
  first : Nat
  limit : Nat
  deriving Lean.ToExpr, DecidableEq, Repr

def number (n : Nat) := Value.primitive (.number (.ofNat n))

def pair (proto : ObjectId) (r : Span) :=
  Arrays.build (some proto) 2 [some (number r.first),some (number r.limit)]

theorem slots (proto : ObjectId) (r : Span) :
    (pair proto r).own lengthKey = some (Arrays.lengthDesc 2 true) ∧
    (pair proto r).own (indexKey 0) = some (.fresh (number r.first)) ∧
    (pair proto r).own (indexKey 1) = some (.fresh (number r.limit)) := ⟨rfl,rfl,rfl⟩

def Span.Valid (r : Span) (s : Text) := r.first ≤ r.limit ∧ r.limit ≤ s.length

variable {S : Type}

def item (proto : ObjectId) (s : Text) (h : Heap S) :
    Option Span → Option (Value × Heap S)
  | none => some (.undef,h)
  | some r =>
    if r.first ≤ r.limit ∧ r.limit ≤ s.length then
      let (i,u) := h.allocate (pair proto r)
      some (.object i,u)
    else none

inductive Item (proto : ObjectId) (s : Text) (h : Heap S) :
    Option Span → Value → Heap S → Prop where
  | absent : Item proto s h none .undef h
  | pair : Span.Valid r s → h.allocate (RegExpIndices.pair proto r) = (i,u) →
      h.node i = none → u.node i = some (RegExpIndices.pair proto r) →
      Item proto s h (some r) (.object i) u

theorem item_iff {h t : Heap S} : item proto s h r = some (v,t) ↔ Item proto s h r v t := by
  constructor
  · intro ok
    cases r with
    | none => cases ok;exact .absent
    | some r =>
      rw [item] at ok
      split at ok
      next valid =>
        cases ok
        exact .pair valid rfl (h.allocate_fresh (pair proto r)) (h.node_allocate (pair proto r))
      next => cases ok
  · intro done
    cases done with
    | absent => rfl
    | pair valid alloc => unfold Span.Valid at valid;rw [item,ite_eq_left valid,alloc]

def populate (proto : ObjectId) (s : Text) (a : ObjectId) :
    Nat → Heap S → List (Option Span) → Option (Heap S)
  | _,h,[] => some h
  | n,h,r :: rest => do
    let (v,u) ← item proto s h r
    let o ← u.node a
    populate proto s a (n+1) (u.setNode a (o.put (indexKey n) (.fresh v))) rest

inductive Populated (proto : ObjectId) (s : Text) (a : ObjectId) :
    Nat → Heap S → List (Option Span) → Heap S → Prop where
  | nil : Populated proto s a n h [] h
  | cons : Item proto s h r v u → u.node a = some o →
      Populated proto s a (n+1) (u.setNode a (o.put (indexKey n) (.fresh v))) rest t →
      Populated proto s a n h (r :: rest) t

theorem populate_iff {h t : Heap S} :
    populate proto s a n h rs = some t ↔ Populated proto s a n h rs t := by
  constructor
  · intro ok
    induction rs generalizing n h with
    | nil => cases ok;exact .nil
    | cons r rest ih =>
      rw [populate] at ok
      obtain ⟨⟨v,u⟩,entry,tail⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨o,found,tail⟩ := Assign.bind_some_iff.mp tail
      exact .cons (item_iff.mp entry) found (ih tail)
  · intro done
    induction done with
    | nil => rfl
    | cons entry found _ ih =>
      rw [populate,item_iff.mpr entry]
      dsimp only [Bind.bind,Option.bind]
      rw [found];exact ih

end JsProof.Objects.RegExpIndices
