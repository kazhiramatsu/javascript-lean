import Test262AsyncConstructRealm
import Test262AsyncGeneratorRequestsBuffer

/-!
Each trial mutates the same constructor before Reflect.construct
allocates another fresh function and prototype. Only the final body
in the second scenario executes and updates the creator's realm.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncConstruct.Foreign
open GeneratorMeta (World V key generatorProto ancestor unpack)
open Values (Datum Text)

inductive Sample where
  | scalar (v : Datum)
  | symbol
  deriving Repr, DecidableEq, Lean.ToExpr

def Sample.eval (h : World) : Sample → V × World
  | .scalar v => (.primitive v,h)
  | .symbol => (.symbol h.symbol,{h with symbol := h.symbol+1})

structure Snapshot where
  input : Sample
  functionBase : V
  instanceBase : V
  deriving Repr, DecidableEq

def wanted (test : Sample) : Snapshot :=
  ⟨test,.object bBase,.object generatorProto⟩

def trial (h : World) (test : Sample) : Option (World × Snapshot) := do
  let (v,h) := test.eval h
  let h ← put h target "prototype" v
  let (made,t) ← reflect h []
  let actual ← t.parent made.id
  let other ← t.data bCtor (key "prototype")
  guard (actual = other)
  let .object p ← t.data made.id (key "prototype") | none
  pure (t,⟨test,actual,← t.parent p⟩)

theorem first_trial (v : V) (test : Sample) :
    ∃ t, trial (pair v) test = some (t,wanted test) := by
  cases test <;> exact ⟨_,rfl⟩

def many (h : World) : List Sample → Option (World × List Snapshot)
  | [] => some (h,[])
  | x::xs => do
    let (t,event) ← trial h x
    let (u,events) ← many t xs
    pure (u,event::events)

inductive Runs : World → List Sample → World → List Snapshot → Prop where
  | done : Runs h [] h []
  | next : trial h x = some (t,e) → Runs t xs u events → Runs h (x::xs) u (e::events)

theorem many_iff {h u : World} {xs : List Sample} {events : List Snapshot} :
    many h xs = some (u,events) ↔ Runs h xs u events := by
  constructor
  · intro ok
    induction xs generalizing h events with
    | nil => cases ok; exact .done
    | cons x xs ih =>
      obtain ⟨⟨t,event⟩,one,ok⟩ := unpack ok
      obtain ⟨⟨v,more⟩,after,ok⟩ := unpack ok
      cases ok
      exact .next one (ih after)
  · intro run
    induction run with
    | done => rfl
    | next first _ ih =>
      rw [many,first]
      change (many _ _ >>= _) = _
      rw [ih]; rfl

theorem all_checks {h u : World} {xs : List Sample} {events : List Snapshot}
    (run : Runs h xs u events) : events.length = xs.length := by
  induction run with
  | done => rfl
  | next _ _ ih => exact congrArg Nat.succ ih

theorem default_direct {replacement : V} {base : Nat} (work : Work)
    (p : getProto (pair replacement) = some base) :
    let (fn,t) := allocate (pair replacement) base work
    t.parent fn.id = some (.object base) ∧
    t.data fn.id (key "prototype") = some (.object 21) ∧
    t.parent 21 = some (.object generatorProto) ∧
    fn.home = globalA ∧ getProto (pair replacement) = some base := by
  obtain ⟨_,home,proto,own,parent,_⟩ := fresh_layout replacement base work
  exact ⟨proto,own,parent,home,p⟩

structure Activation where
  generator : Nat
  code : Created
  deriving Repr

def call (h : World) (made : Created) : Option (Activation × World) := do
  guard (h.role made.id).callable
  let .object proto ← h.data made.id (key "prototype") | none
  let (i,t) := h.fresh .plain {prototype := some proto}
  pure (⟨i,made⟩,t)

theorem local_chain (d : Datum) (work : Work) :
    let (fn,h) := allocate (pair (.primitive d)) bBase work
    ∃ a t, call h fn = some (a,t) ∧ a.code.home = globalA ∧
      t.instanceTest (.object a.generator) aObjectCtor = some true ∧
      GeneratorMeta.Chain t.heap GeneratorMeta.objectProto a.generator 12 true ∧
      GeneratorMeta.Chain t.heap bObject a.generator 12 false := by
  exact ⟨_,_,rfl,rfl,rfl,GeneratorMeta.ancestor_iff.mp rfl,GeneratorMeta.ancestor_iff.mp rfl⟩

def increment (h : World) (home n : Nat) : Option World := do
  let .primitive (.number x) ← h.data home (key "calls") | none
  let y ← CallbackScripts.exactAdd x (.ofNat n)
  put h home "calls" (.primitive (.number y))

abbrev Tasks := Async.State Unit
def settled : Option Tasks :=
  ({} : Tasks).alloc.settle 0 (AsyncGeneratorRequests.ended.result 0)

def pull (h : World) (a : Activation) : Option (World × Tasks) := do
  let .increment n := a.code.work | none
  let t ← increment h a.code.home n
  pure (t,← settled)

theorem returned {h t : World} {a : Activation} {ps : Tasks} (ok : pull h a = some (t,ps)) :
    ∃ n, a.code.work = .increment n ∧ increment h a.code.home n = some t ∧
      ps.lookup 0 = some (.settled (AsyncGeneratorRequests.ended.result 0)) ∧
      ps.queue = [] ∧ ps.unhandled = [] := by
  unfold pull at ok
  cases k : a.code.work with
  | empty => rw [k] at ok; cases ok
  | increment n =>
    rw [k] at ok
    obtain ⟨next,written,ok⟩ := unpack ok
    cases ok
    exact ⟨n,rfl,written,rfl,rfl,rfl⟩

end JsProof.Test262.AsyncConstruct.Foreign
