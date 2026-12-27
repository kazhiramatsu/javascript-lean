import ObjectClassFill
import ObjectIntegrityProxy

/-!
Public field installation through [[DefineOwnProperty]]. The operations
below retain the effectful initializer and forward the complete fresh
descriptor. A false result becomes TypeError, while a trap exception
survives unchanged. Ordinary receivers agree with the ordinary fill rule.
-/
set_option backward.match.sparseCases false

namespace JsProof.Objects.ClassDefinition
open Compound (chain)
open Integrity.Proxy (Hooks)

variable {S A : Type}

def routed (ops : Hooks S) (h : Heap S) (id : ObjectId) (k : Key) (v : Value) :
    Option (Outcome S Value) :=
  chain (Integrity.Proxy.define ops h id k (.full (.fresh v))) fun accepted t =>
    some (Properties.Method.result id accepted .object,t)

def fillVia (ops : Hooks S) (start : Start S A) (id : ObjectId) (h : Heap S) :
    List (Pending A) → Option (Outcome S Unit)
  | [] => some (.normal (),h)
  | x::xs =>
    chain (start h id x.init) fun v t =>
      chain (routed ops t id x.name v) fun _ u =>
        fillVia ops start id u xs

variable {ops : Hooks S} {h t u : Heap S} {id target handler f : ObjectId}
  {k : Key} {v e : Value} {start : Start S A} {p : Pending A} {ps : List (Pending A)}

theorem routed_ordinary (base : ops.base.link h id = .ordinary) :
    routed ops h id k v = writeField h id k v := by
  rw [routed,Integrity.Proxy.define,Proxies.dispatch,base]
  unfold writeField install Properties.applyOne
  dsimp only [Integrity.ordinary]
  cases h.node id with
  | none => rfl
  | some o =>
    dsimp only [Bind.bind,Option.bind]
    cases Properties.define o k (.full (.fresh v)) <;> rfl

theorem fillVia_ordinary (base : ∀ state, ops.base.link state id = .ordinary) :
    fillVia ops start id h ps = fill start id h ps := by
  induction ps generalizing h with
  | nil => rfl
  | cons x xs ih =>
    rw [fillVia,fill]
    cases start h id x.init with
    | none => rfl
    | some pair =>
      obtain ⟨result,t⟩ := pair
      cases result with
      | typeError | throwValue => rfl
      | normal v =>
        change chain (routed ops t id x.name v) _ = chain (writeField t id x.name v) _
        rw [routed_ordinary (base t)]
        cases writeField t id x.name v with
        | none => rfl
        | some pair =>
          obtain ⟨status,u⟩ := pair
          cases status with
          | typeError | throwValue => rfl
          | normal => exact ih

theorem routed_true
    (done : Integrity.Proxy.define ops h id k (.full (.fresh v)) = some (.normal true,t)) :
    routed ops h id k v = some (.normal (.object id),t) := by rw [routed,done]; rfl

theorem routed_false
    (done : Integrity.Proxy.define ops h id k (.full (.fresh v)) = some (.normal false,t)) :
    routed ops h id k v = some (.typeError,t) := by rw [routed,done]; rfl

theorem routed_throw (live : ops.base.link h id = .live target handler)
    (base : ops.base.link h target = .ordinary)
    (look : ops.base.lookup h handler .define = (.normal (some f),t))
    (failed : ops.define t f handler target k (.full (.fresh v)) = (.throwValue e,u)) :
    routed ops h id k v = some (.throwValue e,u) := by
  rw [routed,Integrity.Proxy.define,Proxies.trapped_after_lookup live base look,failed]
  rfl

theorem skip_after_type_error
    (first : start h id p.init = some (.normal v,t))
    (bad : routed ops t id p.name v = some (.typeError,u)) :
    fillVia ops start id h (p::ps) = some (.typeError,u) := by
  rw [fillVia,first]
  change chain (routed ops t id p.name v) _ = _
  rw [bad];rfl

theorem skip_after_trap
    (first : start h id p.init = some (.normal v,t))
    (bad : routed ops t id p.name v = some (.throwValue e,u)) :
    fillVia ops start id h (p::ps) = some (.throwValue e,u) := by
  rw [fillVia,first]
  change chain (routed ops t id p.name v) _ = _
  rw [bad];rfl

inductive FilledVia (ops : Hooks S) (start : Start S A) (id : ObjectId) :
    Heap S → List (Pending A) → Heap S → Prop where
  | nil {h : Heap S} : FilledVia ops start id h [] h
  | cons {h t u w : Heap S} {p : Pending A} {ps : List (Pending A)} {v : Value} :
      start h id p.init = some (.normal v,t) →
      Integrity.Proxy.define ops t id p.name (.full (.fresh v)) = some (.normal true,u) →
      FilledVia ops start id u ps w → FilledVia ops start id h (p::ps) w

theorem filledVia_iff :
    fillVia ops start id h ps = some (.normal (),t) ↔ FilledVia ops start id h ps t := by
  constructor
  · intro ok
    induction ps generalizing h with
    | nil => cases ok;exact .nil
    | cons x xs ih =>
      rw [fillVia] at ok
      cases init : start h id x.init with
      | none => rw [init] at ok;cases ok
      | some pair =>
        obtain ⟨result,u⟩ := pair
        rw [init] at ok
        cases result with
        | typeError | throwValue => cases ok
        | normal v =>
          change chain (routed ops u id x.name v) _ = _ at ok
          rw [routed] at ok
          cases step : Integrity.Proxy.define ops u id x.name (.full (.fresh v)) with
          | none => rw [step] at ok; cases ok
          | some pair =>
            obtain ⟨result,w⟩ := pair
            rw [step] at ok
            cases result with
            | typeError | throwValue => cases ok
            | normal success =>
              cases success with
              | false => cases ok
              | true => exact .cons init step (ih ok)
  · intro ok
    induction ok with
    | nil => rfl
    | @cons h t u w p ps v init step _ ih =>
      rw [fillVia,init]
      change chain (routed ops t id p.name v) _ = _
      rw [routed_true step];exact ih

end JsProof.Objects.ClassDefinition
