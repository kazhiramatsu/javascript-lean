import Test262DateBrandRead
import ObjectCallbackFrames

/-!
The counter lives in heap.extra. The argument's own valueOf holds
a closure whose call increments it. A successful prelude installs that
property before the receiver tests. Empty arguments objects agree on
the observable projection in strict and sloppy code.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateBrand
open Objects Objects.Dates
open GeneratorMeta (V key num str ascii flag)

open DateRealm (Realm)
variable {r : Realm} {w t : World Nat}

def closure (r : Realm) : Object := {prototype := some r.functionProto}

def argument (r : Realm) (f : ObjectId) : Object :=
  ({prototype := some r.objectProto} : Object).put (key "valueOf") (.fresh (.object f))

def counting (w : World Nat) : Objects.Completion V × World Nat :=
  (.normal (num 1),{w with heap := {w.heap with extra := w.heap.extra + 1}})

def Available (r : Realm) (setter : Bool) (w : World Nat) (args : List V) : Prop :=
  if setter then
    ∃ i f, args = [.object i] ∧ w.heap.node i = some (argument r f) ∧
      w.heap.node f = some (closure r) ∧ IntrinsicOwn.Reads w.heap i (key "valueOf") (.object f) ∧
      (counting w).2.heap.extra = w.heap.extra + 1
  else args = []

theorem Available.keep {b args} (ready : Available r b w args) (pres : w.extendsHeap t) :
    Available r b t args := by
  unfold Available at *
  split at ready
  · rename_i yes
    rw [ite_eq_left yes]
    obtain ⟨i,f,eq,node,fn,_⟩ := ready
    have hit := (pres.2 _ _ node).1
    exact ⟨i,f,eq,hit,(pres.2 _ _ fn).1,IntrinsicOwn.reads hit (Object.own_put _ _ _),rfl⟩
  · rename_i no
    rw [ite_eq_right no]
    exact ready

inductive Prepared (r : Realm) (w : World Nat) : Bool → List V → World Nat → Prop where
  | empty : Prepared r w false [] w
  | valueOf (f : ObjectId) (u : World Nat) : f = w.heap.nodes.length →
      u = w.push (closure r) none →
      Prepared r w true [.object u.heap.nodes.length] (u.push (argument r f) none)

theorem prepared (r : Realm) (w : World Nat) (setter : Bool) :
    ∃ args t, Prepared r w setter args t ∧ w.extendsHeap t ∧ Available r setter t args := by
  cases setter with
  | false => exact ⟨[],w,.empty,World.refl _,rfl⟩
  | true =>
    let f := w.heap.nodes.length
    let u := w.push (closure r) none
    obtain ⟨_,fn,_,start⟩ := World.pushed w (closure r) none
    obtain ⟨_,node,_,finish⟩ := World.pushed u (argument r f) none
    refine ⟨_,_,.valueOf f u rfl rfl,World.append start finish,?_⟩
    exact ⟨_,_,rfl,node,(finish.2 _ _ fn).1,IntrinsicOwn.reads node (Object.own_put _ _ _),rfl⟩

inductive Saved (strict : Bool) (r : Realm) (seed : SymbolId) (w : World Nat) :
    Bool → V → World Nat → Prop where
  | symbol : Saved strict r seed w true (.symbol seed) w
  | arguments : Saved strict r seed w false (.object w.heap.nodes.length)
      (w.push (ArrayCallback.argumentRecord r.objectProto []) none)

inductive Bare (w : World Nat) : V → Prop where
  | symbol : Bare w (.symbol seed)
  | plain : w.heap.node i = some o → w.internal i = none → Bare w (.object i)

theorem saved (strict : Bool) (r : Realm) (seed : SymbolId) (w : World Nat) (symbol : Bool) :
    ∃ v t, Saved strict r seed w symbol v t ∧ w.extendsHeap t ∧ Bare t v := by
  cases symbol with
  | true => exact ⟨_,_,.symbol,World.refl _,.symbol⟩
  | false =>
    obtain ⟨_,node,slot,pres⟩ := World.pushed w (ArrayCallback.argumentRecord r.objectProto []) none
    exact ⟨_,_,.arguments,pres,.plain node slot⟩

theorem Bare.keep {v} (pre : Bare w v) (pres : w.extendsHeap t) : Bare t v := by
  cases pre with
  | symbol => exact .symbol
  | plain node slot => exact .plain (pres.2 _ _ node).1 ((pres.2 _ _ node).2.trans slot)

theorem Bare.empty {v} (pre : Bare w v) : w.slot v = none := by
  cases pre with
  | symbol => rfl
  | plain _ slot => rw [World.slot,slot]; rfl

end JsProof.Test262.DateBrand
