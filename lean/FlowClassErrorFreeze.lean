import FlowClassErrorCatch
import FlowClassIntegrityRun
import Test262SuperErrorsFreeze

/-! Both writes traverse the current prototype chain with the
    original derived receiver. Freeze runs between them, consulting
    all own keys and descriptors. The rejected second assignment
    becomes a TypeError in strict mode and is silent otherwise. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.SuperErrors.ErrorFlow
open GeneratorMeta (V key str num)
open ObjectBox (World State put)
open CompoundAccess (plain constant)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test)
open Flow.Effect (Implements)
open SuperMethod (Host Name Scope)
open SuperMethod.MethodFlow (Code Answer noCalls no_calls installMethod install_effect
  entry entry_effect layout make)

def write (s : Scope) (name : Name) (v : V) : Code Bool :=
  .read fun h => fetch (h.node s.home) fun o =>
  fetch o.prototype fun base =>
  (Flow.OrdinaryAccess.set noCalls base (.string name.text) v (.object s.self)
    h.nodes.length).bind fun
    | .normal ok => .done ok
    | _ => .blocked "unexpected setter exception"

theorem write_effect (s name v h) :
    effect (write s name v) h = set s name v h := by
  unfold write set
  rw [effect]
  cases h.node s.home with
  | none => rfl
  | some o =>
    dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
    cases o.prototype with
    | none => rfl
    | some base =>
      dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
      rw [sequence,effect_of_implements (Flow.OrdinaryAccess.set_iff no_calls ..)]
      cases Objects.set plain.calls h base (.string name.text) v (.object s.self)
          h.nodes.length with
      | none => rfl
      | some r => rcases r with ⟨_|_|_,_⟩ <;> rfl

def outcome (s : Scope) : Option Expected → Code Unit
  | some want => insist (decide (s.strict = true)) (handle want none .typeError)
  | none => insist (decide (s.strict = false)) (.done ())

def inspect (f : Freeze) (s : Scope) : Code Unit :=
  .read fun h => fetch (h.node s.self) fun o =>
  insist (decide (o.extensible = false)) <|
  insist (decide (o.own (key "x") = some (.data (num f.before) false true false))) <|
  insist (decide (o.own (key "y") = none)) <|
  outcome s f.caught

theorem inspect_effect (f s h) :
    effect (inspect f s) h = (f.verify s h).map fun t => ((),t) := by
  unfold inspect Freeze.verify
  rw [effect]
  cases h.node s.self with
  | none => rfl
  | some o =>
    dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
    cases decide (o.extensible = false)
    · rfl
    cases decide (o.own (key "x") = some (.data (num f.before) false true false))
    · rfl
    cases decide (o.own (key "y") = none)
    · rfl
    cases f.caught with
    | none =>
      change effect (outcome s none) h = _
      rw [outcome]
      cases decide (s.strict = false) <;> rfl
    | some want =>
      change effect (outcome s (some want)) h = _
      rw [outcome]
      cases decide (s.strict = true)
      · rfl
      exact handle_effect want none .typeError h

def freeze (f : Freeze) (s : Scope) : Code Unit :=
  (write s f.first (num f.before)).bind fun
    | false => .blocked "initial assignment failed"
    | true =>
      (Flow.Integrity.run (Flow.Integrity.methods Objects.Integrity.ordinary)
        s.self (.set .frozen)).bind fun
        | .normal true =>
          (write s f.second (num f.after)).bind fun
            | true => .blocked "assignment succeeded after freeze"
            | false => inspect f s
        | _ => .blocked "freeze failed"

theorem freeze_effect (f s h) :
    effect (freeze f s) h = (f.run s h).map fun t => ((),t) := by
  unfold freeze Freeze.run
  rw [sequence,write_effect]
  cases set s f.first (num f.before) h with
  | none => rfl
  | some r =>
    rcases r with ⟨_|_,t⟩
    · rfl
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [sequence,effect_of_implements (Flow.Integrity.run_iff
      (Flow.Integrity.models machine Objects.Integrity.ordinary) s.self (.set .frozen))]
    cases Objects.Integrity.run Objects.Integrity.ordinary t s.self (.set .frozen) with
    | none => rfl
    | some r =>
      rcases r with ⟨⟨_|_⟩|_|_,u⟩ <;> try rfl
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [sequence,write_effect]
      cases set s f.second (num f.after) u with
      | none => rfl
      | some r =>
        rcases r with ⟨_|_,w⟩
        · exact inspect_effect f s w
        · rfl

end JsProof.Test262.SuperErrors.ErrorFlow
