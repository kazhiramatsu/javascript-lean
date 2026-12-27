import Test262AsyncConstructForeign

/-!
The body of a dynamic async generator runs only when next() is
called. The global binding and the generator's prototype chain are local
to the creator. The internal function prototype comes from newTarget.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncConstruct.Foreign
open GeneratorMeta (V key generatorProto generatorBase objectProto ancestor unpack)
open Values (Text)
abbrev Store := GeneratorMeta.World

structure Ready where
  active : Activation
  paused : Store

def prepare (source : Text) : Option Ready := do
  let h ← put fresh globalA "calls" (.primitive (.number (.ofNat 0)))
  let h ← put h target "prototype" (.primitive .null)
  let (fn,t) ← reflect h [source]
  let expected ← t.data bCtor (key "prototype")
  let actual ← t.parent fn.id
  guard (actual = expected)
  let .object p ← t.data fn.id (key "prototype") | none
  let localBase ← t.parent p
  guard (localBase = .object generatorProto)
  let (a,u) ← call t fn
  guard (← u.instanceTest (.object a.generator) aObjectCtor)
  pure ⟨a,u⟩

structure End where
  ready : Ready
  heap : Store
  tasks : Tasks

def run (source : Text) : Option End := do
  let r ← prepare source
  let (h,ps) ← pull r.paused r.active
  pure ⟨r,h,ps⟩

def counter (n : Nat) := Objects.Value.primitive (.number (.ofNat n))

def observations (e : End) (n : Nat) : Bool :=
  let fn := e.ready.active.code
  let paused := e.ready.paused
  let gen := e.ready.active.generator
  decide (fn.home = globalA) &&
  decide (paused.data globalA (key "calls") = some (counter 0)) &&
  decide (paused.parent fn.id = some (.object bBase)) &&
  decide (paused.parent gen = paused.data fn.id (key "prototype")) &&
  decide (paused.parent gen = some (.object 21)) &&
  decide (paused.parent 21 = some (.object generatorProto)) &&
  decide (ancestor paused.heap objectProto gen 12 = some true) &&
  decide (ancestor paused.heap bObject gen 12 = some false) &&
  decide (e.heap.data globalA (key "calls") = some (counter n))

def Exact (e : End) (n : Nat) : Prop :=
  let fn := e.ready.active.code
  let paused := e.ready.paused
  let gen := e.ready.active.generator
  fn.home = globalA ∧
  paused.data globalA (key "calls") = some (counter 0) ∧
  paused.parent fn.id = some (.object bBase) ∧
  paused.parent gen = paused.data fn.id (key "prototype") ∧
  paused.parent gen = some (.object 21) ∧
  paused.parent 21 = some (.object generatorProto) ∧
  GeneratorMeta.Chain paused.heap objectProto gen 12 true ∧
  GeneratorMeta.Chain paused.heap bObject gen 12 false ∧
  e.heap.data globalA (key "calls") = some (counter n)

theorem exact_iff (e : End) (n : Nat) : observations e n = true ↔ Exact e n := by
  simp only [observations,Exact,Bool.and_eq_true,decide_eq_true_eq,
    GeneratorMeta.ancestor_iff,and_assoc]

theorem side_effect {source : Text} {e : End} {expected : Nat}
    (ok : run source = some e) (post : Exact e expected) :
    prepare source = some e.ready ∧
    (∃ n, e.ready.active.code.work = .increment n ∧
      increment e.ready.paused globalA n = some e.heap) ∧
    e.tasks.lookup 0 = some (.settled (AsyncGeneratorRequests.ended.result 0)) ∧
    e.tasks.queue = [] ∧ e.tasks.unhandled = [] := by
  obtain ⟨r,before,ok⟩ := unpack ok
  obtain ⟨⟨h,ps⟩,step,ok⟩ := unpack ok
  cases ok
  obtain ⟨n,work,write,result⟩ := returned step
  have home : r.active.code.home = globalA := post.1
  rw [home] at write
  exact ⟨before,⟨n,work,write⟩,result⟩

inductive Script where
  | loop (tests : List Sample)
  | effect (source : Text) (expected : Nat)
  deriving Repr, Lean.ToExpr

def Script.realms : Script → Nat
  | .loop _ => 1
  | .effect .. => 2

def Script.Success : Script → Prop
  | .loop tests => tests ≠ [] ∧ ∃ t, Runs fresh tests t (tests.map wanted)
  | .effect source expected => ∃ e, run source = some e ∧ Exact e expected

def evaluate : Script → Bool
  | .loop tests => !tests.isEmpty && (many fresh tests).any
      (fun result => decide (result.2 = tests.map wanted))
  | .effect source expected => (run source).any (fun e => observations e expected)

theorem evaluate_iff (script : Script) : evaluate script = true ↔ script.Success := by
  cases script with
  | loop tests =>
    rw [evaluate,Script.Success,Bool.and_eq_true]
    constructor
    · rintro ⟨nonempty,ok⟩
      cases h : many fresh tests with
      | none => rw [h] at ok; cases ok
      | some result =>
        obtain ⟨t,events⟩ := result
        rw [h] at ok
        have eq : events = tests.map wanted := of_decide_eq_true ok
        rw [eq] at h
        refine ⟨?_,t,many_iff.mp h⟩
        intro empty; rw [empty] at nonempty;cases nonempty
    · rintro ⟨ne,t,h⟩
      rw [many_iff.mpr h]
      refine ⟨?_,decide_eq_true (Eq.refl (tests.map wanted))⟩
      cases tests with
      | nil => exact False.elim (ne rfl)
      | cons => rfl
  | effect source expected =>
    rw [evaluate,Script.Success]
    constructor
    · intro ok
      cases h : run source with
      | none => rw [h] at ok;cases ok
      | some e =>
        rw [h] at ok
        exact ⟨_,rfl,(exact_iff ..).mp ok⟩
    · rintro ⟨e,h,post⟩
      rw [h]
      exact (exact_iff ..).mpr post

end JsProof.Test262.AsyncConstruct.Foreign
