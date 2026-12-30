import Test262SmStrictMethodLookup

/-!
The first element expression performs a second ToObject. The second element expression copies the frame value. Both external reads have to succeed against fresh own data properties.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictMethod
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)


open SmStrictReceiver (Store calls initial proto)
open Objects.Iteration

open SmStrictPut (same assignment props realm)
open SmStrictReceiver (Frame recv)



def pair (x : V) := Arrays.build factory.prototype 2 [some method,some x]

def finishArray (h u : Store) (x : V) :=
  factory.commit u h.nodes.length [some method,some x]

theorem done {h s u} (got : Lookup (factory.reserve h) s u) (x : V) :
    ∃ z, finishArray h u x = some z ∧ z.node h.nodes.length = some (pair x) := by
  obtain ⟨_,_,_,fresh,_⟩ := got.box
  have placed : (factory.reserve h).node h.nodes.length = some factory.blank :=
    h.node_allocate factory.blank
  exact ⟨_,rfl,Heap.node_setNode (fresh.kept _ _ placed) _⟩

def atSlot (h : Store) (i j : Nat) (want : V) : Option Unit := do
  let (.normal v,_) ← get calls h i (Assign.indexKey j) (.object i) 1 | none
  guard (decide (v = want))

theorem checked {h i j want} (ok : atSlot h i j want = some ()) :
    Get calls h i (Assign.indexKey j) (.object i) 1 (.normal want,h) := by
  obtain ⟨⟨c,t⟩,hit,ok⟩ := unpack ok
  cases c with
  | normal v =>
    have eq : v = want := of_decide_eq_true (guarded ok)
    rw [eq] at hit
    obtain ⟨d,search,read⟩ := get_iff.mpr hit
    cases SmStrictReceiver.fixed read
    exact ⟨d,search,read⟩
  | _ => cases ok

structure Returned (h t : Store) (s outer : Text) (x : V) : Prop where
  result : ∃ u, Lookup (factory.reserve h) s u ∧ finishArray h u x = some t
  node : t.node h.nodes.length = some (pair x)
  first : Get calls t h.nodes.length (Assign.indexKey 0) (.object h.nodes.length) 1 (.normal method,t)
  last : Get calls t h.nodes.length (Assign.indexKey 1) (.object h.nodes.length) 1 (.normal (string outer),t)
  value : string outer = x

def returned (h : Store) (s outer : Text) : Option Store := do
  let u ← lookup (factory.reserve h) s
  let t ← finishArray h u (string s)
  atSlot t h.nodes.length 0 method
  atSlot t h.nodes.length 1 (string outer)
  pure t

theorem sent {h s outer t} (ok : returned h s outer = some t) :
    Returned h t s outer (string s) := by
  obtain ⟨u,first,ok⟩ := unpack ok
  obtain ⟨z,written,ok⟩ := unpack ok
  obtain ⟨⟨⟩,idx,ok⟩ := unpack ok
  obtain ⟨⟨⟩,endIndex,ok⟩ := unpack ok
  cases ok
  obtain ⟨_,hit,node⟩ := done (looked first) (string s)
  cases Option.some.inj (written.symm.trans hit)
  have saved : Get calls t h.nodes.length (Assign.indexKey 1) (.object h.nodes.length) 1
      (.normal (string s),t) := ⟨_,.own node rfl,.data⟩
  have sameValue := Option.some.inj ((get_iff.mp (checked endIndex)).symm.trans (get_iff.mp saved))
  exact ⟨⟨u,looked first,written⟩,node,checked idx,checked endIndex,
    Objects.Completion.normal.inj (Prod.mk.inj sameValue).1⟩

end JsProof.Test262.SmStrictMethod
