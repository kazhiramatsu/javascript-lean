import JModelArrayIntrinsicRead
import Test262ArrayIntrinsicRevoke

/-!
The forwarding getter performs revocation before the target Get.
The proxy remains the receiver and the revoker runs with undefined
as this. Recording these calls is part of the state transition.
-/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayIntrinsicVM
open Objects Test262
open GeneratorMeta (V key flag)
open Test262.ObjectTag (World callback record link keyValue)
open Test262.ObjectTag.TagFlow (Code note disable disabled variableAt variable_effect)
open Flow.Linear (machine effect insist sequence)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Gate (after allow)
open Flow (Runs)
variable {h t : World} {f i handler target : ObjectId} {k : Key} {v : V}

def revoke (i : ObjectId) : Code Unit :=
  (variableAt "revoke").bind fun
    | .object fn => .read fun h =>
      match callback h fn with
      | some (.revoke target) =>
        insist (decide (i = target)) <|
          (note (.callback fn .undef [])).bind fun _ => disable i
      | _ => .blocked "missing revoker"
    | _ => .blocked "invalid revoker binding"

theorem revoke_effect (i h) :
    effect (revoke i) h = (ArrayIntrinsic.revoke h i).map receipt := by
  rw [revoke,ArrayIntrinsic.revoke]
  apply after (variable_effect ..)
  intro value
  cases value with
  | object fn =>
    dsimp only [effect]
    cases callback h fn with
    | none => rfl
    | some cb =>
      cases cb with
      | revoke target =>
        apply allow
        intro _
        exact disabled i (record h (.callback fn .undef []))
      | _ => rfl
  | _ => rfl

def event (f handler target : ObjectId) (k : Key) (v : V) :=
  ObjectTag.Event.callback f (.object handler) [.object target,keyValue k,v]

def during (i : ObjectId) : Code Unit :=
  (variableAt "revokeOnGet").bind fun
    | .primitive (.flag b) => if b then revoke i else .done ()
    | _ => .blocked "expected Boolean revokeOnGet"

theorem during_effect (i h) : effect (during i) h =
    (do
      let .primitive (.flag b) ← ObjectTag.lookup h "revokeOnGet" | none
      if b then ArrayIntrinsic.revoke h i else some h).map receipt := by
  rw [during]
  apply after (variable_effect ..)
  intro value
  cases value with
  | primitive d =>
    cases d with
    | flag b => cases b <;> first | rfl | exact revoke_effect i h
    | _ => rfl
  | _ => rfl

def enterTrap (f handler target : ObjectId) (k : Key) : V → Code Unit
  | .object i => .read fun h =>
    match callback h f with
    | some (.selfRevoke "revoke") =>
      insist (decide (ObjectTag.lookup h "proxyTarget" = some (.object target) ∧
        ObjectTag.lookup h "proxy" = some (.object i))) <|
      (note (event f handler target k (.object i))).bind fun _ => during i
    | _ => .blocked "unexpected proxy getter"
  | _ => .blocked "invalid proxy receiver"

theorem enter_effect (f handler target k v h) :
    effect (enterTrap f handler target k v) h =
      (ArrayIntrinsic.enter h f handler target k v).map receipt := by
  cases v with
  | object id =>
    rw [enterTrap,effect,ArrayIntrinsic.enter]
    cases callback h f with
    | none => rfl
    | some cb =>
      cases cb with
      | selfRevoke name =>
        by_cases same : name = "revoke"
        · cases same
          apply allow
          intro _
          exact during_effect id (record h (event f handler target k (.object id)))
        · have ne : some (ObjectTag.Callback.selfRevoke name) ≠ some (.selfRevoke "revoke") :=
            fun eq => by cases eq; contradiction
          rw [enterTrap.match_1.eq_2 _ _ _ _ ne,ArrayIntrinsic.enter.match_2.eq_2 _ _ _ _ ne]
          rfl
      | _ => rfl
  | _ => rfl

theorem enter_iff : Runs machine (enterTrap f handler target k v) h () t ↔
    ArrayIntrinsic.enter h f handler target k v = some t :=
  Flow.VM.execution_iff.symm.trans (Flow.Linear.Commands.trace (enter_effect ..))

theorem revocation (ran : Runs machine (enterTrap f handler target k v) h () t)
    (marker : callback h f = some (.selfRevoke "revoke"))
    (armed : ObjectTag.lookup (record h (event f handler target k v)) "revokeOnGet" =
      some (flag true)) :
    ∃ i fn, v = .object i ∧ ObjectTag.lookup h "proxyTarget" = some (.object target) ∧
      ObjectTag.lookup h "proxy" = some v ∧
      let next := record h (event f handler target k v)
      ObjectTag.lookup next "revoke" = some (.object fn) ∧
      callback next fn = some (.revoke i) ∧
      t = ObjectTag.revoke (record next (.callback fn .undef [])) i ∧ link t i = .revoked := by
  obtain ⟨i,b,recv,base,who,condition,_,on⟩ := ArrayIntrinsic.entered marker (enter_iff.mp ran)
  have eq : b = true := by cases Option.some.inj (condition.symm.trans armed);rfl
  obtain ⟨fn,read,what,heap,flagged⟩ := ArrayIntrinsic.revoked (on eq).1
  exact ⟨i,fn,recv,base,who,read,what,heap,flagged⟩

end JsProof.JSCert.Registered.ArrayIntrinsicVM
