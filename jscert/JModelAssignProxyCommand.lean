import JModelAssignProxyInvoke

/-! Allocate the proxy target, handler and both methods in order,
then bind the proxy itself. Comparison operands are read from the
live post-call state, preserving symbol identity. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ProxyCopy
open Objects (Heap Object ObjectId Descriptor Key Outcome)
open Objects.Assign (program Event)
open Objects.Proxies (Report)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch insist runs_iff)
open Flow.Linear.Commands (receipt exact_run)
open Test262.ProxyAssignments (Realm Binding hooks methods OwnTrap KeysTrap KeyTerm KeyResult)
variable {i : ObjectId} {h u t : Realm} {k : Key} {b : Binding} {A : Type}

open Test262.ProxyAssignments (Call Statement Methods install materialize step simple)
open Flow.Linear.Gate (found allow given)

def alloc (o : Object) : Code ObjectId :=
  .read fun h =>
    let (id,t) := h.allocate o
    .write t (.done id)

def create (name : String) (entry : Option (Values.Text × Values.Datum))
    (traps : Methods) : Code Unit :=
  let properties := match entry with
    | none => []
    | some (k,v) => [(Key.string k,Descriptor.fresh (.primitive v))]
  (alloc { properties := properties }).bind fun target =>
    (alloc {}).bind fun handler =>
      (alloc {}).bind fun keys =>
        (alloc {}).bind fun own =>
          (alloc {}).bind fun id => .read fun h =>
            .write {h with extra := {h.extra with binding := some ⟨name,id,target,handler,keys,own,traps⟩}} (.done ())

theorem created (name entry traps h) :
    effect (create name entry traps) h = some ((),install h name entry traps) := rfl

def command (cmp : Bool) : Statement → Code Unit
  | .target => .read fun h =>
    insist h.extra.receiver.isNone <| (alloc {}).bind fun id => .read fun t =>
      .write {t with extra := {t.extra with receiver := some id}} (.done ())
  | .result => .read fun h =>
    insist h.extra.result.isNone <|
      .write {h with extra := {h.extra with result := some none}} (.done ())
  | .count => .read fun h =>
    insist h.extra.count.isNone <|
      .write {h with extra := {h.extra with count := some 0}} (.done ())
  | .startLog => .read fun h =>
    insist (cmp && h.extra.log.isNone) <|
      .write {h with extra := {h.extra with log := some []}} (.done ())
  | .keyList terms => .read fun h =>
    insist h.extra.keys.isNone <| (list terms).bind fun keys => .read fun t =>
      .write {t with extra := {t.extra with keys := some keys}} (.done ())
  | .proxy id entry traps => .read fun h =>
    insist h.extra.binding.isNone (create id entry traps)
  | .checkCount n => .read fun h =>
    if h.extra.count = some n then .done () else .blocked "count mismatch"
  | .absent key => .read fun h =>
    fetch h.extra.receiver fun target =>
      .read fun u => fetch (u.node target) fun o =>
        insist (o.own (.string key)).isNone (.done ())
  | .identical => .read fun h =>
    fetch h.extra.receiver fun target =>
      insist (decide (h.extra.result = some (some target))) (.done ())
  | .compare => .read fun h =>
    fetch h.extra.keys fun keys =>
      if cmp ∧ h.extra.log = some keys then .done () else .blocked "log mismatch"
  | .invoke a use => invoke a use

theorem command_effect (cmp s h) :
    effect (command cmp s) h = (step cmp h s).map receipt := by
  cases s with
  | invoke => exact invoke_effect _ _ _ _
  | target | result | count | startLog | proxy =>
    dsimp only [command,effect,step,simple]
    apply allow
    intro _
    rfl
  | keyList terms =>
    dsimp only [command,effect,step,simple]
    apply allow
    intro _
    rw [sequence,materialized]
    cases materialize h terms
    rfl
  | checkCount n =>
    dsimp only [command,effect,step,simple]
    by_cases eq : h.extra.count = some n
    · rw [ite_eq_left eq,ite_eq_left eq]; rfl
    · rw [ite_eq_right eq,ite_eq_right eq]; rfl
  | absent key =>
    dsimp only [command,effect,step,simple]
    apply found
    intro target
    rw [effect]
    apply found
    intro o
    apply allow
    intro _
    rfl
  | identical =>
    dsimp only [command,effect,step,simple]
    apply found
    intro target
    apply given
    intro _
    rfl
  | compare =>
    dsimp only [command,effect,step,simple]
    cases h.extra.keys with
    | none => rfl
    | some keys =>
      dsimp only [fetch]
      by_cases eq : cmp ∧ h.extra.log = some keys
      · rw [ite_eq_left eq,ite_eq_left eq]; rfl
      · rw [ite_eq_right eq,ite_eq_right eq]; rfl

end JsProof.JSCert.Registered.ProxyCopy
