import Test262RegExpFactoryUnique

/-! Re-read the array binding and the indexed data for each
operand. Equality is computed on object identities and then proved
equivalent to equality of the two in-range indices. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpFactory
open Objects
open StringScripts (getter)
open StringFlags (Realm)
open Assign (indexKey)

def element (p : Program) (t : Realm) (a : ObjectId) (n : Nat) : Option ObjectId :=
  if n < p.count ∧ (RegExpBirth.lookup p.array a).check t.heap then do
    let (.object i,_) ← StringMutation.read t.heap a (indexKey n) | none
    return i
  else none

structure Observed (p : Program) (t : Realm) (a : ObjectId) (n : Nat) (i : ObjectId) : Prop where
  valid : n < p.count
  ref : (RegExpBirth.lookup p.array a).Read t.heap
  read : Get getter t.heap a (indexKey n) (.object a) 3 (.normal (.object i),t.heap)
  stored : Cell t a n i

theorem observed {p : Program} (good : Distinct t a p.count) (ok : element p t a n = some i) :
    Observed p t a n i := by
  unfold element at ok
  split at ok
  next cond =>
    obtain ⟨⟨v,h⟩,hit,done⟩ := Assign.bind_some_iff.mp ok
    have keep := RegExpExecReuse.preserved hit
    subst h
    cases v with
    | object j =>
      cases done
      obtain ⟨k,c,_⟩ := good n cond.1
      have read := StringMutation.read_iff.mp hit
      cases read.deterministic (c.slot.read getter)
      exact ⟨cond.1,RegExpMatch.Lookup.read cond.2,read,c⟩
    | _ => cases done
  next => cases ok

def query (p : Program) (t : Realm) (a : ObjectId) : Option Bool := do
  let i ← element p t a p.left
  let j ← element p t a p.right
  return decide (i = j)

def Answer (p : Program) (t : Realm) (a : ObjectId) :=
  ∃ i j, Observed p t a p.left i ∧ Observed p t a p.right j ∧
    decide (i = j) = p.sameSlot ∧ (p.sameSlot = true ↔ p.left = p.right)

theorem answer {p : Program} (good : Distinct t a p.count) (ok : query p t a = some p.sameSlot) :
    Answer p t a := by
  obtain ⟨i,x,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨j,y,done⟩ := Assign.bind_some_iff.mp rest
  have l := observed good x
  have r := observed good y
  have eq : decide (i = j) = p.sameSlot := Option.some.inj done
  refine ⟨i,j,l,r,eq,?_⟩
  rw [← eq,decide_eq_true_eq]
  exact same_iff good l.valid r.valid l.stored.slot r.stored.slot

end JsProof.Test262.RegExpFactory
