import Test262BlockBindingsCells

/-!
A block function is instantiated at block entry, so its captured references include uninitialized cells. At the declaration, Annex B.3.2.1 copies it into the hidden function-scope variable only in non-strict Functions. Subsequent invocation uses the captured chain and the current store. Function object identity and callability are the only projected object operations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BlockBindings
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open EvalLexical (Binding select)
open LexicalInit (install access)
open AnnexProperty (allowed permit)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)

def State.saveFunction (s : State) : Option State := do
  let (i,w) := s.env.realm.functions.fresh .ordinary
    (GeneratorMeta.fn GeneratorMeta.functionProto "f" 0)
  let t ← s.init "f" (.object i)
  let env := {t.env with realm := {s.env.realm with functions := w}}
  pure {t with env := env, nested := some ⟨i,s.env.active⟩}

def behind : List Binding → Option (List Binding)
  | [] => none
  | b :: bs => if b.name = "f" then some bs else behind bs

def State.copy (s : State) : Option State := do
  let k ← s.nested
  let v ← s.load "f"
  guard (v = .object k.id)
  if s.strict then pure s else do
    let outside ← behind s.env.active
    let old := {s with env := {s.env with active := outside}}
    let t ← old.store "f" v
    pure (restore s t)

def State.capture (s : State) : Option State := do
  let k ← s.nested
  let v ← s.load "f"
  guard (v = .object k.id)
  pure {s with env := {s.env with active := k.captured}, log := .entered k.id :: s.log}

theorem saved {s t} (ok : State.saveFunction s = some t) :
    ∃ i, t.nested = some ⟨i,s.env.active⟩ ∧
      s.env.realm.functions.heap.node i = none ∧
      t.env.realm.functions.heap.node i = some (GeneratorMeta.fn GeneratorMeta.functionProto "f" 0) ∧
      t.env.realm.functions.role i = .ordinary ∧ t.env.active = s.env.active := by
  obtain ⟨u,init,ok⟩ := unpack ok
  obtain ⟨_,_,init⟩ := unpack init
  obtain ⟨_,_,init⟩ := unpack init
  cases init
  cases ok
  refine ⟨_,rfl,Objects.Heap.allocate_fresh _ (GeneratorMeta.fn GeneratorMeta.functionProto "f" 0),Objects.Heap.node_allocate _ _,?_,rfl⟩
  let i := s.env.realm.functions.heap.nodes.length
  change GeneratorMeta.slot i ((i,.ordinary) :: s.env.realm.functions.slots) = .ordinary
  rw [GeneratorMeta.slot,ite_eq_left rfl]

theorem captured {s t} (ok : State.capture s = some t) :
    ∃ k, s.nested = some k ∧ s.load "f" = some (.object k.id) ∧
      t.env.active = k.captured ∧ t.env.memory = s.env.memory ∧ t.env.next = s.env.next ∧
      t.log = .entered k.id :: s.log := by
  obtain ⟨k,found,ok⟩ := unpack ok
  obtain ⟨v,load,ok⟩ := unpack ok
  obtain ⟨_,checked,ok⟩ := unpack ok
  cases ok
  rw [allowed checked] at load
  exact ⟨k,found,load,rfl,rfl,rfl,rfl⟩

theorem strict_copy {s t} (ok : State.copy s = some t) (strict : s.strict = true) :
    t = s := by
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨_,_,ok⟩ := unpack ok
  obtain ⟨_,_,ok⟩ := unpack ok
  rw [ite_eq_left strict] at ok
  cases ok
  rfl

theorem sloppy_copy {s t} (ok : State.copy s = some t) (sloppy : s.strict = false) :
    ∃ k outside u, s.nested = some k ∧ behind s.env.active = some outside ∧
      State.store {s with env := {s.env with active := outside}} "f" (.object k.id) = some u ∧
      t = restore s u := by
  obtain ⟨k,found,ok⟩ := unpack ok
  obtain ⟨v,_,ok⟩ := unpack ok
  obtain ⟨_,checked,ok⟩ := unpack ok
  rw [ite_eq_right (by rw [sloppy]; decide : s.strict ≠ true)] at ok
  obtain ⟨outside,foundOuter,ok⟩ := unpack ok
  obtain ⟨u,assigned,ok⟩ := unpack ok
  cases ok
  rw [allowed checked] at assigned
  exact ⟨k,outside,u,found,foundOuter,assigned,rfl⟩

end JsProof.Test262.BlockBindings
