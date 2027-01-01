import FlowClassMethodSetup
import FlowClassSuperDirect

/-! In the instance case the receiver starts out unbound. The
    constructor resolves and invokes its parent, binds this and runs
    the element step before the new receiver enters the method. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.SuperMethod.MethodFlow
open Values (Text)
open Objects (ObjectId Object)
open GeneratorMeta (V key str)
open ObjectBox (World State)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain constant)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test)
open Flow.Effect (Implements)
open Objects.Compound.Property (Hooks)

def constructThis (base child : Layout) : Code ObjectId :=
  (Flow.Constructor.direct (Delete.operations base child.ctor) child.ctor).bind fun
    | .normal id =>
      .read fun t =>
      insist (decide (ObjectBox.lookup t Delete.thisName = some (.object id))) <|
      fetch (t.node id) fun o =>
      insist (decide (o.prototype = some child.prototype)) (.done id)
    | .stopped .. | .initializer .. => .blocked "super construction failed"

theorem instance_effect (base child h) :
    effect (constructThis base child) h = Delete.construct base child h := by
  unfold constructThis Delete.construct
  rw [sequence,Flow.Constructor.direct_effect]
  cases SuperCall.run (Delete.operations base child.ctor) child.ctor h with
  | mk out t =>
    cases out with
    | stopped _ _ | initializer _ _ => rfl
    | normal id =>
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [effect]
      cases decide (ObjectBox.lookup t Delete.thisName = some (.object id))
      · rfl
      cases t.node id with
      | none => rfl
      | some o =>
        change effect (insist (decide (o.prototype = some child.prototype)) (.done id)) t =
          ((guard (decide (o.prototype = some child.prototype)) : Option Unit) >>= fun _ => some (id,t))
        rw [test]; rfl

def methodPair : Code (ObjectId × ObjectId) :=
  (layout none).bind fun base =>
  (installMethod .cls base.prototype).bind fun before =>
  (layout (some base)).bind fun child =>
  (installMethod .cls child.prototype).bind fun after =>
  (constructThis base child).bind fun self =>
    .read fun h =>
    insist (decide (ObjectBox.read h self (key "method") = some (.object after))) <|
    insist (decide (ObjectBox.read h base.prototype (key "method") = some (.object before))) <|
    .done (child.prototype,self)

theorem method_pair :
    effect methodPair Delete.initial =
      Delete.enterMethod.map (fun r => ((r.1,r.2.1),r.2.2)) := by
  unfold methodPair
  repeat (rw [sequence]; dsimp only [layout,Flow.Linear.emit_effect,Option.bind_eq_bind,Option.bind_some])
  rfl

def instanceReceiver : Code CallSite :=
  methodPair.bind fun pair =>
    let home := pair.1
    let self := pair.2
    .read fun h =>
    fetch (h.node home) fun o =>
    fetch o.prototype fun base =>
    fetch (ObjectBox.read h base (key "method")) fun
      | .object before =>
        fetch (ObjectBox.read h home (key "method")) fun
          | .object after =>
            insist (decide (home ≠ self)) <|
            insist (decide (before ≠ after)) <|
            (entry true home self after).bind fun scope =>
              .read fun t => .done ⟨scope,before,none,t⟩
          | _ => .blocked "missing child method"
      | _ => .blocked "missing parent method"

theorem instance_receiver :
    effect instanceReceiver Delete.initial =
      instanceSite.map (fun site => (site,site.heap)) := by
  unfold instanceReceiver instanceSite
  rw [sequence,method_pair]
  cases Delete.enterMethod with
  | none => rfl
  | some pair =>
    rcases pair with ⟨home,self,h⟩
    dsimp only [Option.map,Option.bind_eq_bind,Option.bind_some]
    rw [effect]
    cases h.node home with
    | none => rfl
    | some o =>
      try dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
      cases o.prototype with
      | none => rfl
      | some base =>
        try dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
        cases ObjectBox.read h base (key "method") with
        | none => rfl
        | some v =>
          cases v with
          | primitive _ | symbol _ => rfl
          | object before =>
            try dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
            cases ObjectBox.read h home (key "method") with
            | none => rfl
            | some w =>
              cases w with
              | primitive _ | symbol _ => rfl
              | object after =>
                try dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
                cases decide (home ≠ self)
                · rfl
                cases decide (before ≠ after)
                · rfl
                change effect (Flow.Plan.bind _ _) h = _
                rw [sequence,entry_effect]
                cases enter true h home self after <;> rfl

end JsProof.Test262.SuperMethod.MethodFlow
