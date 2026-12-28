import Test262IteratorPlanOperation

/-!
A probe creates a fresh iterator or reads the exact object identity
of a previously bound iterator. Binding a helper invalidates the old
raw receiver. Each call checks the intrinsic on the prototype chain. Exceptions are compared by
constructor identity, never merely by the presence of a throw. The heap
and lexical return counter persist across the entire source.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorPlan
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assignment.Closing (Hooks returnKey)
open Iteration (Record Demand)

def reserve (s : State) (b : Binding) (x : String) : Option State :=
  match b,s.bindings.lookup x with
  | .constant,none => some {s with bindings := (x,false)::s.bindings}
  | .mutable,none => some {s with bindings := (x,true)::s.bindings}
  | .update,some true => some s
  | _,_ => none

def activate (h : Memory) (i : ObjectId) :=
  {h with extra := {h.extra with active := some i}}

structure Launch where
  state : State
  target : ObjectId
  base : ObjectId
  stage : Bool
  action : Apply

def derivedCall (s : State) (x : String) (a : Apply) (stage : Bool) : Option Launch := do
  let target ← s.classes.lookup x
  let (i,h) ← construct s.heap target
  return ⟨{s with heap := activate h i},i,i,stage,a⟩

def borrowed (s : State) (v : Datum) (a : Apply) (stage : Bool) : Launch :=
  let (id,h) := s.heap.allocate {properties := [(nextKey,.fresh (.primitive v))]}
  ⟨{s with heap := activate h id},id,iterProto,stage,a⟩

def remember (name : String) (cfg : Launch) :=
  let receiver := if cfg.stage then none else some cfg.target
  let state := {cfg.state with receivers := (name,receiver)::cfg.state.receivers}
  {cfg with state := state}

def prepare (s : State) : Probe → Option Launch
  | .again x a => do
    let some i ← s.receivers.lookup x | none
    return ⟨{s with heap := activate s.heap i},i,i,false,a⟩
  | .borrowed v a => some (borrowed s v a false)
  | .fresh b name init invoke => do
    let s ← reserve s b name
    match init,invoke with
    | .instance x,some a => return remember name (← derivedCall s x a false)
    | .chained x a,none => return remember name (← derivedCall s x a true)
    | .borrowed v a,none => return remember name (borrowed s v a true)
    | _,_ => none

theorem repeated_receiver {s : State} {x i} (a : Apply)
    (bound : s.receivers.lookup x = some (some i)) :
    prepare s (.again x a) = some ⟨{s with heap := activate s.heap i},i,i,false,a⟩ := by
  rw [prepare,bound]
  rfl

theorem no_helper_reuse {s : State} {x} (a : Apply)
    (helper : s.receivers.lookup x = some none) :
    prepare s (.again x a) = none := by
  rw [prepare,helper]
  rfl

def found (h : Memory) (msg : Option String) : Objects.Completion Unit → Bool
  | .normal () => msg.isNone
  | .typeError => decide (msg = some "TypeError")
  | .throwValue (.object i) =>
    match msg with
    | none => false
    | some x => match h.extra.errors.lookup x with
      | some ctor => decide (staticRead h i (key "constructor") = some (.object ctor))
      | none => false
  | _ => false

theorem constructor_observed {h x i} (ok : found h (some x) (.throwValue (.object i)) = true) :
    ∃ id, h.extra.errors.lookup x = some id ∧
      Get call h i (key "constructor") (.object i) h.nodes.length (.normal (.object id),h) := by
  unfold found at ok
  dsimp only at ok
  split at ok
  next id known => exact ⟨id,known,static_get (of_decide_eq_true ok) call⟩
  · cases ok

def acquired (cfg : Launch) : Bool :=
  decide (staticRead cfg.state.heap cfg.base (key cfg.action.method.label) =
    some (.object cfg.action.method.id))

def observe (s : State) (p : Probe) (expected : Option String) : Option State := do
  let cfg ← prepare s p
  guard (acquired cfg)
  let (exit,h) ← operate cfg.action cfg.stage cfg.state.heap cfg.target
  guard (!h.extra.invalid && found h expected exit)
  return {cfg.state with heap := h}

def Observed (s : State) (p : Probe) (expected : Option String) (z : State) :=
  ∃ cfg exit h, prepare s p = some cfg ∧ acquired cfg = true ∧
    Operated cfg.action cfg.stage cfg.state.heap cfg.target (exit,h) ∧
    h.extra.invalid = false ∧ found h expected exit = true ∧ z = {cfg.state with heap := h}

theorem method_lookup {cfg : Launch} (ok : acquired cfg = true) :
    Get call cfg.state.heap cfg.base (key cfg.action.method.label) (.object cfg.base)
      cfg.state.heap.nodes.length (.normal (.object cfg.action.method.id),cfg.state.heap) :=
  static_get (of_decide_eq_true ok) call

theorem observe_iff {s p expected z} : observe s p expected = some z ↔ Observed s p expected z := by
  constructor
  · intro ok
    obtain ⟨cfg,setup,rest⟩ := unpack ok
    obtain ⟨_,yes,rest⟩ := unpack rest
    have hit := guarded yes
    obtain ⟨⟨exit,h⟩,op,rest⟩ := unpack rest
    obtain ⟨_,ok',eq⟩ := unpack rest
    obtain ⟨valid,check⟩ := Bool.and_eq_true_iff.mp (guarded ok')
    cases eq
    exact ⟨_,_,_,setup,hit,operate_iff.mp op,(by cases yes : h.extra.invalid; rfl; rw [yes] at valid; cases valid),check,rfl⟩
  · rintro ⟨cfg,exit,h,setup,hit,op,valid,check,rfl⟩
    have g : (guard (acquired cfg) : Option Unit) = some () := by rw [hit]; rfl
    have k : (guard (!h.extra.invalid && found h expected exit) : Option Unit) = some () := by
      rw [valid,check]; rfl
    exact repack setup (repack g (repack (operate_iff.mpr op) (repack k rfl)))

def statement (s : State) : Command → Option State
  | .error x => extendError s x
  | .classDef d => subclass s d
  | .counter => do
    guard (s.heap.extra.counter.isNone)
    let h := {s.heap with extra := {s.heap.extra with counter := some (.ofNat 0)}}
    return {s with heap := h}
  | .calls n => do
    guard (decide (s.heap.extra.counter = some (.ofNat n)))
    return s
  | .observe .. => none

def run (s : State) : Command → Option State
  | .observe p msg => observe s p msg
  | cmd => statement s cmd

def Step (s z : State) : Command → Prop
  | .observe p msg => Observed s p msg z
  | cmd => statement s cmd = some z

theorem step_iff {s z cmd} : run s cmd = some z ↔ Step s z cmd := by
  cases cmd <;> first | exact observe_iff | rfl
end JsProof.Test262.IteratorPlan
