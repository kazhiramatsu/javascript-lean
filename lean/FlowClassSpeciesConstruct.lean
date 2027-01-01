import FlowClassSpeciesLookup

/-! A constructor first allocates with the selected prototype. It
    records this and the single size argument before running the body. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SpeciesScripts.SpeciesFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)

def fresh (size : Nat) : ResultCode ObjectId :=
  if size ≤ Arrays.maxLength then
    .read fun h =>
      let (id,t) := h.allocate (Arrays.build (some ArrayScripts.arrayProto) size [])
      .write (mark t id) (.done (.normal id))
  else emit fun h => raises h .range

theorem fresh_effect (size h) : effect (fresh size) h = freshArray h size := by
  rw [fresh,freshArray]
  by_cases fits : size ≤ Arrays.maxLength
  · rw [ite_eq_left fits,ite_eq_left fits]; rfl
  rw [ite_eq_right fits,ite_eq_right fits]
  rfl

def selectResult (target : ObjectId) (value : V) : ResultCode ObjectId :=
  .done (.normal (match value with | .object other => other | _ => target))

def constructBody (target size : Nat) : Body → ResultCode ObjectId
  | .species => .blocked "non-constructor"
  | .block layout => .read fun h =>
    fetch (establish h target layout) fun t => .write t (.done (.normal target))
  | code => Flow.ObjectEffect.next (body (.object target) [index size] code) (selectResult target)

theorem ordinary_body (target size code h) :
    effect (Flow.ObjectEffect.next (body (.object target) [index size] code)
      (selectResult target)) h =
      (runBody h (.object target) [index size] code).bind fun result =>
        Outcome.bind result fun value t =>
          match value with
          | .object other => some (.normal other,t)
          | _ => some (.normal target,t) := by
  rw [Flow.ObjectEffect.next,sequence,body_effect]
  cases runBody h (.object target) [index size] code with
  | none => rfl
  | some pair =>
    obtain ⟨a,t⟩ := pair
    cases a with
    | normal v => cases v <;> rfl
    | _ => rfl

def withPrototype (id size : Nat) (b : Body) : Option Descriptor → ResultCode ObjectId
  | some (.data (.object proto) ..) => .read fun h =>
    let (target,t) := h.allocate {prototype := some proto}
    .write (note t id (.object target) [index size]) (constructBody target size b)
  | _ => .blocked "expected own data prototype"

def user (id size : Nat) : ResultCode ObjectId :=
  .read fun h => fetch (entry id h.extra.functions) fun b =>
    fetch (h.node id) fun fn => withPrototype id size b (fn.own prototypeKey)

theorem user_effect (id size h) : effect (user id size) h = userConstruct h id size := by
  rw [user,effect,userConstruct]
  apply Reads.visit
  intro b
  apply Reads.visit
  intro fn
  dsimp only
  cases fn.own prototypeKey with
  | none => rfl
  | some d =>
    cases d with
    | accessor => rfl
    | data v =>
      cases v with
      | object proto =>
        cases b with
        | species => rfl
        | block layout =>
          rw [withPrototype,effect,effect,constructBody,effect]
          exact Reads.visit fun _ => rfl
        | _ => exact ordinary_body _ _ _ _
      | _ => rfl

def construct (id size : Nat) : ResultCode ObjectId :=
  (resolve id).bind fun
  | none => .done .typeError
  | some base => if base = ArrayScripts.arrayCtor then fresh size else user base size

theorem construct_effect (id size h) : effect (construct id size) h = SpeciesScripts.construct h id size := by
  rw [construct,SpeciesScripts.construct]
  apply (resolved id h).then_do
  intro resolved
  cases resolved with
  | none => rfl
  | some base =>
    dsimp only [directConstruct]
    by_cases intrinsic : base = ArrayScripts.arrayCtor
    · rw [ite_eq_left intrinsic,ite_eq_left intrinsic]
      exact fresh_effect _ _
    rw [ite_eq_right intrinsic,ite_eq_right intrinsic]
    exact user_effect _ _ _

end JsProof.Test262.SpeciesScripts.SpeciesFlow
