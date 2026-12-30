import Test262SmClassEvalBody

/-!
Fresh base and derived constructors use independent prototype chains. The first successful command binds the receiver and later reads leave its object and the class links unchanged.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassEval
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)



open SmIntrinsicError (Checked Ready next)
open TryCatch (World)
open Classes.Derived (State Env install intrinsic functionPrototype objectPrototype)


open Classes.Derived (ctor proto)

structure Linked (fromEnv : Env) (parent : Nat) (up : Option Nat)
    (owner : Classes.Installed) (toEnv : Env) : Prop where
  fresh : fromEnv.h.node owner.ctor = none
  construct : toEnv.h.node owner.ctor = some (ctor parent owner.proto)
  instanceLink : toEnv.h.node owner.proto = some (proto up owner.ctor)
  retained : ∀ i o, fromEnv.h.node i = some o → toEnv.h.node i = some o

theorem links (env : Env) (name : Option String) (parent : Nat) (up : Option Nat) :
    let (owner,t) := install env name parent up
    Linked env parent up owner t := by
  let k := ctor parent (env.h.nodes.length + 1)
  let p := proto up env.h.nodes.length
  have length : (env.h.allocate k).2.nodes.length = env.h.nodes.length+1 := by
    simp only [Heap.allocate,List.length_append,List.length_cons,List.length_nil]
  have slot : ((env.h.allocate k).2.allocate p).2.node env.h.nodes.length =
      some (ctor parent (env.h.allocate k).2.nodes.length) := by
    rw [length]
    exact Heap.allocate_preserves (env.h.node_allocate k) p
  have kept : ∀ i o, env.h.node i = some o →
      ((env.h.allocate k).2.allocate p).2.node i = some o :=
    fun _ _ hit => Heap.allocate_preserves (Heap.allocate_preserves hit k) p
  cases name <;> exact ⟨env.h.allocate_fresh k,slot,(env.h.allocate k).2.node_allocate p,kept⟩

theorem created (env : Env) (name : Option String) (errors : World) :
    let s := create env name errors
    s.frame.self = none ∧ ∃ parent, s.frame.parent = some parent ∧
      s.frame.env.h.node parent.ctor = some (ctor functionPrototype parent.proto) ∧
      s.frame.env.h.node parent.proto = some (proto (some objectPrototype) parent.ctor) ∧
      s.frame.env.h.node s.frame.child.ctor = some (ctor parent.ctor s.frame.child.proto) ∧
      s.frame.env.h.node s.frame.child.proto = some (proto (some parent.proto) s.frame.child.ctor) ∧
      ∀ i o, env.h.node i = some o → s.frame.env.h.node i = some o := by
  let pair := install env none functionPrototype (some objectPrototype)
  have a := links env none functionPrototype (some objectPrototype)
  have b := links pair.2 name pair.1.ctor (some pair.1.proto)
  exact ⟨rfl,pair.1,rfl,b.retained _ _ a.construct,b.retained _ _ a.instanceLink,
    b.construct,b.instanceLink,fun _ _ hit => b.retained _ _ (a.retained _ _ hit)⟩

theorem Stable.bound {s t i j} (ok : Stable s t i) (old : s.frame.self = some j) :
    j = i ∧ t.frame.env.h = s.frame.env.h := by
  have h := ok.2.2
  rw [old] at h
  exact h

theorem Stable.fresh {s t i} (ok : Stable s t i) (old : s.frame.self = none) :
    i = s.frame.env.h.nodes.length ∧
      t.frame.env.h = (s.frame.env.h.allocate (instanceObj s)).2 := by
  have h := ok.2.2
  rw [old] at h
  exact h

theorem Did.stable {s c t} (ok : Did s c t) : ∃ i, Stable s t i := by
  cases ok with
  | evaluate read => exact ⟨_,read.receiver⟩
  | same a b _ =>
    have eq := (b.receiver.bound a.receiver.1).2
    refine ⟨_,b.receiver.1,b.receiver.2.1.trans a.receiver.2.1,?_⟩
    have h := a.receiver.2.2
    generalize ha : s.frame.self = opt at *
    cases opt with
    | none => exact ⟨h.1,eq.trans h.2⟩
    | some prior => exact ⟨h.1,eq.trans h.2⟩

theorem Commands.keeps {s cs t i} (ok : Commands s cs t) (old : s.frame.self = some i) :
    t.frame.self = some i ∧ t.frame.env.h = s.frame.env.h := by
  induction ok with
  | done => exact ⟨old,rfl⟩
  | step one _ ih =>
    obtain ⟨_,effect⟩ := one.stable
    obtain ⟨rfl,eq⟩ := effect.bound old
    have rest := ih effect.1
    exact ⟨rest.1,rest.2.trans eq⟩

theorem Commands.fresh {s cs t i} (ok : Commands s cs t) (old : s.frame.self = none)
    (done : t.frame.self = some i) :
    i = s.frame.env.h.nodes.length ∧
    t.frame.env.h = (s.frame.env.h.allocate (instanceObj s)).2 := by
  cases ok with
  | done => cases old.symm.trans done
  | step one tail =>
    obtain ⟨_,effect⟩ := one.stable
    have first := effect.fresh old
    have rest := tail.keeps effect.1
    cases Option.some.inj (rest.1.symm.trans done)
    exact ⟨first.1,rest.2.trans first.2⟩

end JsProof.Test262.SmClassEval
