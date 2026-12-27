import Test262SpeciesCaptureSlots
import Test262SpeciesEditClass

/-! A plain base constructor captures arguments in a predeclared outer
binding. Its longer form records this, increments a counter, and returns
an already allocated array. The unreturned receiver remains observable. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SpeciesCaptures
open Objects
open SpeciesScripts (put objectNamed)

structure Exports where
  receiver : String
  result : String
  count : String
  start : Nat
  amount : Nat
  existing : String
  deriving Lean.ToExpr, Repr

structure Code where
  args : String
  globals : Option Exports
  deriving Lean.ToExpr, Repr

structure Entry where
  receiver : ObjectId
  args : ObjectId
  heap : Realm

def enter (h : Realm) (fn proto n : Nat) : Entry :=
  let (receiver,t) := SpeciesProperties.beginCall h fn proto n
  let (args,u) := t.allocate (slots n)
  ⟨receiver,args,u⟩

theorem entry_shape (h : Realm) (fn proto n : Nat) :
    let frame := enter h fn proto n
    h.node frame.receiver = none ∧ frame.receiver ≠ frame.args ∧
    frame.heap.node frame.receiver = some {prototype := some proto} ∧
    frame.heap.node frame.args = some (slots n) ∧
    frame.heap.extra.calls = (fn,.object frame.receiver,[SpeciesScripts.index n]) :: h.extra.calls := by
  obtain ⟨fresh,self,log⟩ := SpeciesProperties.fresh_receiver h fn proto n
  obtain ⟨missing,made,kept⟩ := allocated (SpeciesProperties.beginCall h fn proto n).2 n
  refine ⟨fresh,?_,kept _ _ self,made,log⟩
  intro eq
  have atArgs := congrArg (SpeciesProperties.beginCall h fn proto n).2.node eq
  change (SpeciesProperties.beginCall h fn proto n).2.node _ =
    (SpeciesProperties.beginCall h fn proto n).2.node _ at atArgs
  have inconsistent := self.symm.trans (atArgs.trans missing)
  cases inconsistent

def expose (code : Code) (e : Entry) : Option Realm :=
  match code.globals with
    | none => some e.heap
    | some names => do
      let u ← SpeciesScripts.increase e.heap names.count names.amount
      return put u names.receiver (.object e.receiver)

def record (code : Code) (e : Entry) : Option Realm := do
  let t ← expose code e
  return put t code.args (.object e.args)

def target (code : Code) (e : Entry) (h : Realm) : Option ObjectId :=
  match code.globals with
  | none => some e.receiver
  | some names => objectNamed h names.existing

def construct (code : Code) (h : Realm) (fn n : Nat) : Option (Outcome State ObjectId) := do
  let proto ← SpeciesProperties.objectPrototype h fn
  let frame := enter h fn proto n
  let t ← record code frame
  let id ← target code frame t
  return (.normal id,t)

def Constructs (code : Code) (h : Realm) (fn n : Nat) (out : Outcome State ObjectId) : Prop :=
  ∃ proto t id, SpeciesProperties.objectPrototype h fn = some proto ∧
    record code (enter h fn proto n) = some t ∧
    target code (enter h fn proto n) t = some id ∧ out = (.normal id,t)

variable {code : Code} {h t : Realm} {fn n : Nat} {out : Outcome State ObjectId}

theorem construct_iff : construct code h fn n = some out ↔ Constructs code h fn n out := by
  constructor
  · intro ok
    obtain ⟨proto,found,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨after,recorded,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨id,selected,eq⟩ := Assign.bind_some_iff.mp rest
    cases eq
    exact ⟨_,_,_,found,recorded,selected,rfl⟩
  · rintro ⟨proto,t,id,found,recorded,selected,rfl⟩
    exact Assign.bind_some_iff.mpr ⟨_,found,Assign.bind_some_iff.mpr ⟨_,recorded,
      Assign.bind_some_iff.mpr ⟨_,selected,rfl⟩⟩⟩

theorem records {e : Entry} (ok : record code e = some t) :
    SpeciesScripts.lookup t code.args = some (.object e.args) ∧
    t.nodes = e.heap.nodes ∧ t.extra.calls = e.heap.extra.calls := by
  obtain ⟨u,saved,eq⟩ := Assign.bind_some_iff.mp ok
  cases eq
  refine ⟨SpeciesScripts.reads_put ..,?_⟩
  unfold expose at saved
  cases details : code.globals with
  | none => rw [details] at saved;cases saved;exact ⟨rfl,rfl⟩
  | some names =>
    rw [details] at saved
    obtain ⟨v,added,eq⟩ := Assign.bind_some_iff.mp saved
    cases eq
    obtain ⟨value,_,rest⟩ := Assign.bind_some_iff.mp added
    cases value with
    | primitive d =>
      cases d with
      | number =>
        obtain ⟨_,_,rest⟩ := Assign.bind_some_iff.mp rest
        obtain ⟨_,_,eq⟩ := Assign.bind_some_iff.mp rest
        cases eq
        exact ⟨rfl,rfl⟩
      | _ => cases rest
    | _ => cases rest

theorem captured {id : ObjectId} (ok : Constructs code h fn n (.normal id,t)) :
    ∃ proto e, SpeciesProperties.objectPrototype h fn = some proto ∧ e = enter h fn proto n ∧
      e.receiver ≠ e.args ∧ t.node e.receiver = some {prototype := some proto} ∧
      SpeciesScripts.lookup t code.args = some (.object e.args) ∧ t.node e.args = some (slots n) ∧
      t.extra.calls = (fn,.object e.receiver,[SpeciesScripts.index n]) :: h.extra.calls ∧
      target code e t = some id := by
  obtain ⟨proto,after,placed,found,saved,chosen,eq⟩ := ok
  cases eq
  obtain ⟨name,nodes,log⟩ := records saved
  obtain ⟨_,different,self,args,called⟩ := entry_shape h fn proto n
  refine ⟨_,_,found,rfl,different,?_,name,?_,log.trans called,chosen⟩
  · rw [Heap.node,nodes]
    exact self
  · rw [Heap.node,nodes]
    exact args

def closure (h : Realm) : ObjectId × Realm :=
  let (fn,t) := SpeciesProperties.closure h 0
  (fn,{t with extra := {t.extra with methods := (fn,⟨true,true⟩) :: t.extra.methods}})

theorem callable_constructor (h : Realm) :
    SpeciesScripts.callable (closure h).2 (.object (closure h).1) = true ∧
    SpeciesEdits.HasConstruct (closure h).2 (closure h).1 := by
  unfold SpeciesScripts.callable SpeciesEdits.HasConstruct
  dsimp only [closure]
  rw [SpeciesScripts.entry_hit]
  exact ⟨rfl,rfl⟩

def species (code : Code) (actor : ObjectId) : ArraySpecies.Ops State :=
  {SpeciesScripts.species with
    construct := fun state id size => if id = actor then construct code state id size else none}

theorem dispatch (slot : SpeciesEdits.HasConstruct h fn) :
    ArraySpecies.finish (species code fn) h n (.object fn) = some out ↔
      Constructs code h fn n out := by
  unfold ArraySpecies.finish
  have yes : ((species code fn).kind h fn).constructible = true := SpeciesEdits.slot_iff.mpr slot
  rw [ite_eq_left yes]
  change (if fn = fn then construct code h fn n else none) = some out ↔ _
  rw [ite_eq_left rfl,construct_iff]

end JsProof.Test262.SpeciesCaptures
