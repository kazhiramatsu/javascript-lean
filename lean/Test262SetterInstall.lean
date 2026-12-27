import Test262SetterCall

/-! Install paired accessors or a hidden coercion method through fresh
own properties. The accessor identities are allocated independently.
A data-valued method with no attribute overrides has all flags false. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SetterScripts
open Objects

structure Machine where
  heap : Realm
  entries : Registry := []

structure Pair where
  object : String
  key : Key
  captured : String
  formal : String
  target : String
  configurable : Bool
  deriving Repr, Lean.ToExpr

def Pair.reader (p : Pair) : SearchEffects.Body :=
  .simple ⟨[],.normal (.name p.captured)⟩

def Pair.getter (p : Pair) (h : Realm) := SearchEffects.register h p.reader
def Pair.setter (p : Pair) (h : Realm) := (p.getter h).2.allocate (CallbackScripts.routine 1)
def Pair.descriptor (p : Pair) (h : Realm) : Descriptor :=
  .accessor (some (p.getter h).1) (some (p.setter h).1) false p.configurable

def Pair.install (p : Pair) (m : Machine) : Option Machine := do
  guard (p.formal != p.target)
  let .object i ← SearchEffects.lookup m.heap p.object | none
  let o ← m.heap.node i
  guard (o.extensible && (o.own p.key).isNone)
  let d := p.descriptor m.heap
  let after ← SearchEffects.updated o p.key d (ArrayScripts.isArray (SearchEffects.project m.heap) i)
  return ⟨(p.setter m.heap).2.setNode i after,((p.setter m.heap).1,p.target) :: m.entries⟩

theorem Pair.distinct (p : Pair) (h : Realm) : (p.getter h).1 ≠ (p.setter h).1 := by
  have own : (p.getter h).2.node (p.getter h).1 = some SearchEffects.routine :=
    h.node_allocate SearchEffects.routine
  have fresh : (p.getter h).2.node (p.setter h).1 = none :=
    (p.getter h).2.allocate_fresh _
  intro eq
  rw [← eq,own] at fresh
  cases fresh

theorem Pair.placed {p : Pair} {m t : Machine} (ok : p.install m = some t) :
    ∃ i o after, SearchEffects.lookup m.heap p.object = some (.object i) ∧
      m.heap.node i = some o ∧ o.own p.key = none ∧
      t.heap.node i = some after ∧ after.own p.key = some (p.descriptor m.heap) ∧
      resolve (p.setter m.heap).1 t.entries = some p.target ∧
      (p.getter m.heap).1 ≠ (p.setter m.heap).1 := by
  unfold Pair.install at ok
  obtain ⟨_,_,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨v,found,rest⟩ := Assign.bind_some_iff.mp rest
  cases v with
  | object i =>
    obtain ⟨o,old,rest⟩ := Assign.bind_some_iff.mp rest
    cases empty : o.own p.key with
    | some d => cases ext : o.extensible <;> rw [ext,empty] at rest <;> cases rest
    | none =>
      obtain ⟨_,_,rest⟩ := Assign.bind_some_iff.mp rest
      obtain ⟨after,placed,eq⟩ := Assign.bind_some_iff.mp rest
      cases eq
      have first : (p.getter m.heap).2.node i = some o :=
        Heap.allocate_preserves old SearchEffects.routine
      have second : (p.setter m.heap).2.node i = some o :=
        Heap.allocate_preserves first (CallbackScripts.routine 1)
      exact ⟨i,o,after,found,old,empty,Heap.node_setNode second _,
        SearchEffects.updated_slot placed,resolves_head _ _ _,p.distinct _⟩
  | _ => cases rest

structure Method where
  object : String
  kind : SearchEffects.HookName
  body : SearchEffects.Program
  deriving Repr, Lean.ToExpr

def Method.install (p : Method) (h : Realm) : Option Realm := do
  let .object i ← SearchEffects.lookup h p.object | none
  let o ← h.node i
  guard (SearchEffects.ordinary h i && o.extensible && (o.own p.kind.key).isNone)
  let (id,next) := SearchEffects.register h (.simple p.body)
  return next.setNode i (o.put p.kind.key (.data (.object id) false false false))

theorem Method.placed {p : Method} {h t : Realm} (ok : p.install h = some t) :
    ∃ i id o, SearchEffects.lookup h p.object = some (.object i) ∧ h.node id = none ∧
      t.node i = some o ∧ o.own p.kind.key = some (.data (.object id) false false false) ∧
      SearchEffects.findBody t id = some (.simple p.body) := by
  unfold Method.install at ok
  obtain ⟨v,found,rest⟩ := Assign.bind_some_iff.mp ok
  cases v with
  | object i =>
    obtain ⟨o,old,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,_,eq⟩ := Assign.bind_some_iff.mp rest
    cases eq
    refine ⟨i,h.nodes.length,_,found,h.allocate_fresh SearchEffects.routine,
      Heap.node_setNode (Heap.allocate_preserves old SearchEffects.routine) _,Object.own_put _ _ _,?_⟩
    change (((h.nodes.length,.simple p.body) :: h.extra.functions).find?
      (fun x => x.1 == h.nodes.length)).map Prod.snd = _
    rw [List.find?_cons]
    dsimp only
    rw [show (h.nodes.length == h.nodes.length) = true from Nat.beq_refl _]
    rfl
  | _ => cases rest

end JsProof.Test262.SetterScripts
