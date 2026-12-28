import Test262IteratorPropsInspect
import Test262IteratorStreamConsume

/-!
Iterator.prototype [ %Symbol.iterator% ] ( ) returns the receiver
unchanged, even for a primitive. A detached call preserves null and
undefined. The for-of body does not mutate its array or iterator,
so walking the dense slots in ascending order suffices.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorProps
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open IteratorPlan (staticRead hidden iterProto iterCtor)
open IteratorTrace (Cell Memory Response data root)
open IteratorShape (ordinary fromId functionProto)
open GeneratorMeta (Probe ascii)
open IntrinsicOwn (Part)

def thisIdentity (h : Memory) (self : V) : Response := (.normal self,h)

theorem identity_object (env : IteratorStream.Env) (h : Memory) (id : ObjectId) :
    thisIdentity h (.object id) = IteratorStream.call env IteratorStream.identityFn (.object id) [] h :=
  (IteratorStream.identity env h id).symm

def leaf (h : Memory) (ordinal : Nat) : Leaf → V × Memory
  | .primitive v => (.primitive v,h)
  | .freshSymbol => (.symbol (ordinal+14),h)
  | .freshObject =>
    let (i,t) := h.allocate {prototype := some root}
    (.object i,t)

def elements (i : ObjectId) : Memory → Nat → List Leaf → Option (List V × Memory)
  | h,_,[] => some ([],h)
  | h,n,v::vs => do
    let (x,t) := leaf h n v
    let u ← Iteration.Collect.put t i n x
    let (ys,z) ← elements i u (n+1) vs
    return (x::ys,z)

theorem element_count {i h n vs xs z} (ok : elements i h n vs = some (xs,z)) :
    xs.length = vs.length := by
  induction vs generalizing h n xs with
  | nil => cases ok;rfl
  | cons v vs ih =>
    obtain ⟨u,_,rest⟩ := unpack ok
    obtain ⟨⟨ys,t⟩,tail,eq⟩ := unpack rest
    cases eq
    exact congrArg Nat.succ (ih tail)

def visit (h : Memory) : List V → Bool
  | [] => true
  | x::xs => decide ((thisIdentity h x).1 = .normal x) && visit h xs

theorem every_value (h : Memory) (xs : List V) : visit h xs = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl,ih⟩

def identity (vs : List Leaf) : Option Unit := do
  let h ← discover false
  let _ ← findMethod false h iterProto
  let (i,h) := h.allocate IteratorStream.fresh
  let (expected,t) ← elements i h 0 vs
  guard (decide (staticRead t i IteratorStream.iteratorKey = some (.object IteratorTrace.valuesFn)))
  let observed ← IteratorStream.readArray t i
  guard (decide (observed = expected))
  guard (visit t observed)

theorem unchanged {vs} (ok : identity vs = some ()) :
    ∃ h i u xs t, discover false = some h ∧
      (∀ calls, Get calls h iterProto IteratorStream.iteratorKey (.object iterProto)
         h.nodes.length (.normal (.object IteratorStream.identityFn),h)) ∧
      h.allocate IteratorStream.fresh = (i,u) ∧ elements i u 0 vs = some (xs,t) ∧
      IteratorStream.readArray t i = some xs ∧ xs.length = vs.length ∧
      (∀ v ∈ xs, thisIdentity t v = (.normal v,t)) := by
  obtain ⟨h,disc,rest⟩ := unpack ok
  obtain ⟨⟨⟩,found,rest⟩ := unpack rest
  obtain ⟨⟨xs,t⟩,made,rest⟩ := unpack rest
  obtain ⟨_,_,rest⟩ := unpack rest
  obtain ⟨actual,seen,rest⟩ := unpack rest
  obtain ⟨_,hit,_⟩ := unpack rest
  have eq : actual = xs := of_decide_eq_true (guarded hit)
  exact ⟨h,_,_,xs,t,disc,method_found found,rfl,made,eq ▸ seen,
    element_count made,fun _ _ => rfl⟩
end JsProof.Test262.IteratorProps
