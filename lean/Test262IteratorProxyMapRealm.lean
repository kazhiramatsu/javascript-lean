import ObjectIteratorProxyMapStep
import Test262IteratorRelay
import Test262IteratorConsumer

/-! Allocate the log as an ordinary array. Each evaluation of the
handler factory, including the one for a bound receiver, allocates
a new handler proxy retaining a reference to this same log. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.IteratorProxyMap
open Objects Values
open GeneratorMeta (V key guarded)
open IteratorTrace (Memory Cell root arrayProto data)
open IteratorTrap (Graph Observer getKey wrap)
open IteratorPlan (staticRead static_get hidden iterProto)
open IteratorShape (functionProto ordinaryFunction)
open IteratorInputs (userNext hooks)
open IteratorClosure (userReturn)
open Keyed.Constructor (nextKey)
open Assignment.Closing (returnKey)

def bindId := IteratorClosure.realm.nodes.length
def initial : Memory :=
  let proto : Object := {prototype := some root,properties := [(key "bind",hidden bindId)]}
  ((IteratorClosure.realm.setNode functionProto proto).allocate ordinaryFunction).2

def handler (log target : ObjectId) (h : Memory) : Graph × Memory :=
  let (dummy,h) := h.allocate {prototype := some root}
  let (fn,h) := h.allocate ordinaryFunction
  let (inner,h) := h.allocate {prototype := some root, properties := [(getKey,.fresh (.object fn))]}
  let (outer,h) := h.allocate {}
  wrap ⟨log,dummy,fn,inner,outer⟩ h target

def graph (log target id : ObjectId) : Graph :=
  ⟨⟨log,id-4,id-3,id-2,id-1⟩,target,id⟩

theorem handler_layout (log target : ObjectId) (h : Memory) :
    let (g,t) := handler log target h
    h.node g.proxy = none ∧ g = graph log target g.proxy ∧
    IteratorTrap.route g t g.proxy = .live target g.relay.outer := by
  have fresh : h.node (h.nodes.length+4) = none := by
    cases e : h.node (h.nodes.length+4) with
    | none => rfl
    | some o => exact False.elim ((Nat.not_lt_of_ge (Nat.le_add_right _ 4)) (Heap.node_lt e))
  simp only [handler,wrap,Heap.allocate,List.length_append,List.length_cons,List.length_nil]
  exact ⟨fresh,rfl,ite_eq_left rfl⟩

inductive Target where
  | literal | derived
  deriving Repr, Lean.ToExpr, DecidableEq

def source : Object := {prototype := some root,properties :=
  [(nextKey,.fresh (.object userNext)),(returnKey,.fresh (.object userReturn))]}

def classField : Option IteratorClosure.Field := some ⟨false,false⟩

def setup : Target → Option (Graph × Memory)
  | .literal => do
    let (log,t) := initial.allocate (Arrays.build (some arrayProto) 0 [])
    let (i,u) := t.allocate source
    let (.normal true,v) ← Prototypes.set u i (some iterProto) | none
    return handler log i v
  | .derived => do
    let (cls,t) ← IteratorLazy.declare initial classField
    let (log,u) := t.allocate (Arrays.build (some arrayProto) 0 [])
    let (i,v) ← IteratorLazy.create u cls none
    let (.normal true,w) ← Objects.set hooks.call v i (key "log") (.object log) (.object i)
      v.nodes.length | none
    return handler log i w

inductive Started : Target → Graph → Memory → Prop where
  | literal {log t i u v g h} :
      initial.allocate (Arrays.build (some arrayProto) 0 []) = (log,t) →
      t.allocate source = (i,u) → Prototypes.Modified u i (some iterProto) (.normal true,v) →
      handler log i v = (g,h) → Started .literal g h
  | derived {cls t log u i v w g h} :
      IteratorLazy.Declared initial classField cls t →
      t.allocate (Arrays.build (some arrayProto) 0 []) = (log,u) →
      IteratorLazy.Created u cls none i v →
      Objects.Set hooks.call v i (key "log") (.object log) (.object i) v.nodes.length
        (.normal true,w) → handler log i w = (g,h) → Started .derived g h

theorem started {target g h} (ok : setup target = some (g,h)) : Started target g h := by
  cases target with
  | literal =>
    rw [setup] at ok
    obtain ⟨out,set,rest⟩ := Assign.bind_some_iff.mp ok
    split at rest
    next eq =>
      cases eq
      exact .literal rfl rfl (Prototypes.set_sound set) (Option.some.inj rest)
    · cases rest
  | derived =>
    rw [setup] at ok
    obtain ⟨⟨cls,t⟩,decl,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨i,v⟩,made,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨out,set,rest⟩ := Assign.bind_some_iff.mp rest
    split at rest
    next eq =>
      cases eq
      exact .derived (IteratorLazy.declared decl) rfl (IteratorLazy.created made)
        (set_iff.mpr set) (Option.some.inj rest)
    · cases rest

end JsProof.Test262.IteratorProxyMap
