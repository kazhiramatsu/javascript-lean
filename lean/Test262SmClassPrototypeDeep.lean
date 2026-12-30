import Test262SmClassMembersNames
import ObjectForInExact

/-!
The structural branch of the pinned deepEqual.js for plain records. Our sufficient check requires the enumeration order already to agree and each visible value to agree by identity. Sorting equal key lists preserves the pairs. No recursive graph comparison or builtin collection is admitted here.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassPrototype
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken booleanToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open Objects.Iteration
open SmClassMembers (held)


def tag : Key := .symbol Symbols.Constant.toStringTag.id

def plain (h : Store) (i : Nat) : Option Unit := do
  let o ← h.node i
  guard (decide (o.prototype = some 0))
  guard ((← search h i tag h.nodes.length).isNone)
  guard ((← search h i SmSuperSpread.symbol h.nodes.length).isNone)

def Plain (h : Store) (i : Nat) :=
  (∃ o, h.node i = some o ∧ o.prototype = some 0) ∧
  Search h i tag h.nodes.length none ∧ Search h i SmSuperSpread.symbol h.nodes.length none

theorem plain_iff {h i} : plain h i = some () ↔ Plain h i := by
  constructor
  · intro ok
    obtain ⟨o,node,a⟩ := unpack ok
    obtain ⟨_,proto,a⟩ := unpack a
    obtain ⟨q,look,a⟩ := unpack a
    obtain ⟨_,gone,a⟩ := unpack a
    obtain ⟨v,iter,empty⟩ := unpack a
    cases q with
    | some _ => cases gone
    | none =>
      cases v with
      | some _ => cases empty
      | none =>
        exact ⟨⟨o,node,of_decide_eq_true (guarded proto)⟩,search_iff.mpr look,search_iff.mpr iter⟩
  · rintro ⟨⟨o,node,proto⟩,look,iter⟩
    exact repack node (repack (held (decide_eq_true proto)) (repack look.run
      (repack (held rfl) (repack iter.run (held rfl)))))

def fields (h : Store) (a b : Nat) : List Text → Option Unit
  | [] => some ()
  | k::ks => do
    let x ← Indexed.read h a (.string k)
    let y ← Indexed.read h b (.string k)
    guard (HarnessSelf.equal x y)
    fields h a b ks

inductive Fields (h : Store) (a b : Nat) : List Text → Prop
  | nil : Fields h a b []
  | cons : Indexed.read h a (.string k) = some x → Indexed.read h b (.string k) = some x →
      Fields h a b ks → Fields h a b (k::ks)

theorem fields_iff {h a b keys} : fields h a b keys = some () ↔ Fields h a b keys := by
  constructor
  · induction keys with
    | nil => exact fun _ => .nil
    | cons k ks ih =>
      intro ok
      obtain ⟨_,read,ok⟩ := unpack ok
      obtain ⟨_,other,ok⟩ := unpack ok
      obtain ⟨_,cmp,rest⟩ := unpack ok
      cases (HarnessSelf.same_iff _ _).mp (guarded cmp)
      exact .cons read other (ih rest)
  · intro ok
    induction ok with
    | nil => rfl
    | cons read other _ ih =>
      exact repack read (repack other (repack (held ((HarnessSelf.same_iff _ _).mpr rfl)) ih))

def deep (h : Store) (a b : Nat) : Option Unit := do
  let () ← plain h a
  let () ← plain h b
  let (xs,_) ← ForIn.run ForIn.still 24 h (ForIn.start a)
  let (ys,_) ← ForIn.run ForIn.still 24 h (ForIn.start b)
  guard (decide (xs = ys))
  fields h a b xs

def Keys (h : Store) (i : Nat) (xs : List Text) :=
  ∃ t, ForIn.run ForIn.still 24 h (ForIn.start i) = some (xs,t)

def Deep (h : Store) (a b : Nat) :=
  Plain h a ∧ Plain h b ∧ ∃ xs, Keys h a xs ∧ Keys h b xs ∧ Fields h a b xs

theorem deep_iff {h a b} : deep h a b = some () ↔ Deep h a b := by
  constructor
  · intro ok
    obtain ⟨⟨⟩,first,ok⟩ := unpack ok
    obtain ⟨⟨⟩,second,ok⟩ := unpack ok
    obtain ⟨⟨xs,_⟩,left,ok⟩ := unpack ok
    obtain ⟨⟨ys,_⟩,right,ok⟩ := unpack ok
    obtain ⟨_,cmp,checked⟩ := unpack ok
    cases of_decide_eq_true (guarded cmp)
    exact ⟨plain_iff.mp first,plain_iff.mp second,xs,⟨_,left⟩,⟨_,right⟩,fields_iff.mp checked⟩
  · rintro ⟨first,second,xs,⟨_,left⟩,⟨_,right⟩,checked⟩
    exact repack (plain_iff.mpr first) (repack (plain_iff.mpr second) (repack left
      (repack right (repack (held (decide_eq_true rfl)) (fields_iff.mpr checked)))))

def Visible (h : Store) (i : Nat) (k : Text) :=
  ∃ n owner d, Search h i (.string k) n (some ⟨owner,d⟩) ∧ d.enumerable = true

theorem Fields.pair {h a b keys k} (ok : Fields h a b keys) (mem : k ∈ keys) :
    ∃ x, ∀ call, Get call h a (.string k) (.object a) h.nodes.length (.normal x,h) ∧
                Get call h b (.string k) (.object b) h.nodes.length (.normal x,h) := by
  induction ok with
  | nil => cases mem
  | cons left right _ ih =>
    cases mem with
    | head => exact ⟨_,fun call => ⟨Indexed.get_data left call,Indexed.get_data right call⟩⟩
    | tail _ mem => exact ih mem

theorem Deep.exact {h a b} (ok : Deep h a b) (k : Text) :
    (Visible h a k ↔ Visible h b k) ∧
    (Visible h a k → ∃ x, ∀ call, Get call h a (.string k) (.object a) h.nodes.length (.normal x,h) ∧
      Get call h b (.string k) (.object b) h.nodes.length (.normal x,h)) := by
  obtain ⟨_,_,_,⟨_,left⟩,⟨_,right⟩,pairs⟩ := ok
  have l := (ForIn.enumeration left).2.2 k
  have r := (ForIn.enumeration right).2.2 k
  exact ⟨l.symm.trans r,fun vis => pairs.pair (l.mpr vis)⟩

end JsProof.Test262.SmClassPrototype
