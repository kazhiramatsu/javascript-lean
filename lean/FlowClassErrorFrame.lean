import FlowClassMethodEntry
import Test262SuperErrorsRealm

/-! A null base arises in two distinct ways. A class can be declared
    with no parent prototype. A literal can have its prototype removed
    after installing the method. Entry uses the resulting live heap. -/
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

def create (host : Host) (nullBase : Bool) : Code Objects.ObjectId :=
  match host with
  | .cls =>
    (layout none).bind fun c =>
      if !nullBase then .done c.prototype
      else .read fun t => fetch (t.node c.prototype) fun o =>
        .write (t.setNode c.prototype {o with prototype := none}) (.done c.prototype)
  | .literal => make {prototype := some ObjectBox.Brand.ordinary.prototype}

theorem create_effect (host b h) : effect (create host b) h = home host b h := by
  cases host
  · cases b
    · rfl
    · unfold create home
      dsimp only []
      rw [sequence]
      dsimp only [layout,Flow.Linear.emit_effect,Option.bind_eq_bind,Option.bind_some]
      rw [ite_eq_right (show (!true) ≠ true by decide),effect]
      cases (AssignmentProperty.declare h none).2.node
        (AssignmentProperty.declare h none).1.prototype <;> rfl
  · rfl

def update (host : Host) (empty : Bool) (id : Objects.ObjectId) : Code Unit :=
  match host,empty with
  | .literal,true =>
    (Flow.ObjectEffect.lift (fun h =>
      Objects.Prototypes.objectSet Objects.Proxies.inert h (.object id) (.primitive .null))).bind fun
      | .normal v => insist (decide (v = .object id)) (.done ())
      | _ => .blocked "cannot set null prototype"
  | _,_ => .done ()

theorem update_effect (host b id h) :
    effect (update host b id) h = (modify host b id h).map fun t => ((),t) := by
  cases host <;> cases b <;> try rfl
  unfold update modify
  rw [sequence,effect_of_implements (Flow.ObjectEffect.atomic _)]
  cases Objects.Prototypes.objectSet Objects.Proxies.inert h (.object id) (.primitive .null) with
  | none => rfl
  | some r =>
    rcases r with ⟨v,t⟩
    cases v with
    | normal v =>
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      cases decide (v = .object id) <;> rfl
    | _ => rfl

def enter (host : Host) (empty strict : Bool) : Code Scope :=
  (create host empty).bind fun id =>
  (installMethod host id).bind fun fn =>
  (update host empty id).bind fun _ =>
    entry (host.strict strict) id id fn

theorem enter_effect (host b strict h) :
    effect (enter host b strict) h = frame host b strict h := by
  unfold enter frame
  rw [sequence,create_effect]
  cases home host b h with
  | none => rfl
  | some r =>
    rcases r with ⟨id,t⟩
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [sequence,install_effect]
    cases SuperMethod.install host t id with
    | none => rfl
    | some r =>
      rcases r with ⟨fn,u⟩
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [sequence,update_effect]
      cases modify host b id u with
      | none => rfl
      | some w =>
        dsimp only [Option.map,Option.bind_eq_bind,Option.bind_some]
        rw [entry_effect]
        cases SuperMethod.enter (host.strict strict) w id id fn <;> rfl

end JsProof.Test262.SuperErrors.ErrorFlow
