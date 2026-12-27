import Test262ObjectTagRealm

/-!
Global Script declaration instantiation. A var named toString shadows an
inherited property by creating an own data entry. Let bindings stay in
a separate store with a temporal dead zone until initialization.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectTag
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (Brand)
open ObjectLineage (globalId objectParent functionParent)
open Tagging (Slots tagKey)
def lexical (h : World) (x : String) : Option (Option V) :=
  (h.extra.lexicals.find? (fun p => p.1 == x)).map Prod.snd

def lookup (h : World) (x : String) : Option V := do
  if let some slot := lexical h x then return ← slot
  let o ← h.node globalId
  let some (.data v true true false) := o.own (key x) | none
  return v

def lexicalWrite (h : World) (x : String) (v : Option V) :=
  {h with extra := {h.extra with lexicals := (x,v)::h.extra.lexicals}}

def reserve (h : World) (isLet : Bool) (x : String) : Option World := do
  guard (binding x && (lexical h x).isNone)
  let o ← h.node globalId
  guard (o.extensible && (o.own (key x)).isNone)
  if isLet then return lexicalWrite h x none
  return h.setNode globalId (o.put (key x) (.data .undef true true false))

def write (h : World) (x : String) (v : V) (first := false) : Option World := do
  match lexical h x with
  | some slot =>
    guard (decide (slot.isNone = first))
    return lexicalWrite h x (some v)
  | none =>
    guard (!first)
    let o ← h.node globalId
    let some (.data _ true true false) := o.own (key x) | none
    return h.setNode globalId (o.put (key x) (.data v true true false))

def prepare (h : World) : Command → Option World
  | .declare isLet x _ => reserve h isLet x
  | _ => some h

variable {h t : World} {x : String} {v : V}

theorem lexical_read (h : World) (x : String) (v : Option V) :
    lookup (lexicalWrite h x v) x = v := by
  have bind : lexical (lexicalWrite h x v) x = some v := by
    change ((List.find? (fun p => p.1 == x)
      ((x,v)::h.extra.lexicals)).map Prod.snd) = some v
    rw [List.find?_cons]
    have eq : (x == x) = true := decide_eq_true rfl
    rw [eq]
    rfl
  rw [lookup,bind]

theorem uninitialized (ok : reserve h true x = some t) :
    lookup t x = none ∧ t.nodes = h.nodes := by
  rw [reserve] at ok
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨_,_,ok⟩ := unpack ok
  cases ok
  exact ⟨lexical_read _ _ _,rfl⟩

theorem global (ok : reserve h false x = some t) :
    ∃ o, h.node globalId = some o ∧ o.own (key x) = none ∧
      t.node globalId = some (o.put (key x) (.data .undef true true false)) ∧
      ∀ j, j ≠ globalId → t.node j = h.node j := by
  rw [reserve] at ok
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨o,node,ok⟩ := unpack ok
  obtain ⟨_,guardedSlot,ok⟩ := unpack ok
  cases ok
  have pair := guarded guardedSlot
  rw [Bool.and_eq_true] at pair
  refine ⟨o,node,?_,Heap.node_setNode node _,fun _ ne => Heap.node_setNode_other _ ne _⟩
  have miss := pair.2
  cases own : o.own (key x) with
  | none => rfl
  | some => rw [own] at miss; cases miss
end JsProof.Test262.ObjectTag
