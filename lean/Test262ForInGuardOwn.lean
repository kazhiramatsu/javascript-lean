import Test262ForInGuardCount

/-!
The enumerated object has three own fields. The only projected
prototype field is the nonenumerable intrinsic hasOwnProperty. Its
lookup and call are pure on already-string keys, so one lookup is
sufficient for folding the three independent counters.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForInGuard
open JsProof.Values (Text)
open GeneratorMeta (ascii key str Store)
open Objects.ForIn (run still Walk start Visible)
open ForOf.Lexical (Atom Answer Memory load globals num)
open Completions (Scalar)

structure Triple (α : Type) where
  first : α
  second : α
  third : α
  deriving Lean.ToExpr, DecidableEq

def observations (o : Objects.Object) (ks : List Text) (q : Triple Text) :=
  Triple.mk (count o q.first ks) (count o q.second ks) (count o q.third ks)

def holder (v : Triple Scalar) :=
  ForInOrder.literal {prototype := some 1}
    [(ascii "prop1",.primitive v.first.datum),
     (ascii "prop2",.primitive v.second.datum),
     (ascii "prop3",.primitive v.third.datum)]

def method := key "hasOwnProperty"

def objectProto :=
  ({} : Objects.Object).put method (.data (.object 2) true false true)

def world (v : Triple Scalar) : Store := ⟨[holder v,objectProto,{}],()⟩

theorem callable (v : Triple Scalar) :
    Objects.Get ForInOrder.inert (world v) 0 method (.object 0) 2 (.normal (.object 2),world v) :=
  ⟨some ⟨1,.data (.object 2) true false true⟩,.parent rfl rfl rfl (.own rfl rfl),.data⟩

def collect (v : Triple Scalar) (qs : Triple Text) : Option (Triple Nat) := do
  let (ks,t) ← run still 8 (world v) (start 0)
  let (.normal (.object 2),h) ← Objects.get ForInOrder.inert t 0 method (.object 0) 2 | none
  let o ← h.node 0
  pure (observations o ks qs)

theorem summary {v qs result} (ok : collect v qs = some result) :
    ∃ ks, Walk still (world v) (start 0) ks (world v) ∧
      result = observations (holder v) ks qs ∧
      ∀ q, count (holder v) q ks ≤ 1 ∧ (count (holder v) q ks = 1 ↔
        ∃ d, (holder v).own (.string q) = some d ∧ d.enumerable = true) := by
  obtain ⟨⟨ks,t⟩,ran,ok⟩ := Objects.ForIn.unpack ok
  have walk := Objects.ForIn.sound ran
  cases walk.unchanged
  dsimp only at ok
  rw [Objects.get_iff.mp (callable v)] at ok
  cases ok
  exact ⟨ks,walk,rfl,fun q => recorded rfl walk q⟩

def names := Triple.mk (ascii "prop1") (ascii "prop2") (ascii "prop3")

def ownKeys := [ascii "prop1",ascii "prop2",ascii "prop3"]

theorem emit {h : Store} {fuel c seen todo k ks}
    (hit : Objects.ForIn.step h c = some (.emit k ⟨some 0,seen,some todo⟩))
    (tail : run still fuel h ⟨some 0,seen,some todo⟩ = some (ks,h)) :
    run still (fuel + 1) h c = some (k::ks,h) := by
  rw [run,hit]
  dsimp only [Bind.bind,Option.bind,still]
  rw [tail]
  rfl

theorem walks (v) : run still 8 (world v) (start 0) = some (ownKeys,world v) := by
  let a := ascii "prop1"
  let b := ascii "prop2"
  let c := ascii "prop3"
  change run still (7+1) (world v) (start 0) = some (a :: b :: c :: [],world v)
  refine emit (seen := [a]) (todo := [b,c]) rfl ?_
  refine emit (seen := [b,a]) (todo := [c]) rfl ?_
  refine emit (seen := [c,b,a]) (todo := []) rfl ?_
  rfl

theorem all_three (v) : collect v names = some ⟨1,1,1⟩ := by
  rw [collect,walks]
  dsimp only
  rfl

end JsProof.Test262.ForInGuard
