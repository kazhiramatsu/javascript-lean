import FlowClassTrapKeys

/-! A truthy write or deletion claim triggers an invariant check.
    A false claim can be returned by Reflect even where a strict
    assignment or delete expression throws. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ProxyEffects.EffectsFlow
open Objects
open GeneratorMeta (V key str num flag)
open Values (Text)
open Flow.Linear (effect machine sequence fetch insist isolate)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Query (Reads)

def bool (v : V) : Code Bool := .done (Properties.truthy v)

def invariant (ok : Bool) (r : ResultValue) : Code ResultValue :=
  .done (if ok then r else .typeError)

def hidden (k : Key) (d : Option Descriptor) : Code ResultValue :=
  .read fun s => invariant (Proxies.honorsOwn s.target k d) (.normal (.own d))

def primitive (strict : Bool) (v : V) : Operation → Code ResultValue
  | .get k =>
    .read fun s => invariant (Proxies.honorsRead v (s.target.own k)) (returned v)
  | .set k value reflect =>
    (bool v).bind fun claim => .read fun s =>
    if claim && !(Proxies.honorsWrite value (s.target.own k)) then .done .typeError
    else .done (assignment strict reflect claim value)
  | .has k =>
    (bool v).bind fun claim => .read fun s =>
    if !claim && !(Proxies.honorsOwn s.target k none) then .done .typeError
    else .done (truth claim)
  | .erase k reflect =>
    (bool v).bind fun claim => .read fun s =>
    if claim && !(Proxies.honorsOwn s.target k none) then .done .typeError
    else .done (deletion strict reflect claim)
  | .define k d =>
    (bool v).bind fun claim => .read fun s =>
    if claim && !(Integrity.Proxy.honorsDefine s.target k d) then .done .typeError
    else .done (truth claim)
  | .extensible =>
    (bool v).bind fun claim => .read fun s =>
    if claim == s.target.extensible then .done (truth claim) else .done .typeError
  | .prevent =>
    (bool v).bind fun claim => .read fun s =>
    if claim && s.target.extensible then .done .typeError else .done (truth claim)
  | .own k =>
    match v with
    | .primitive .undef => hidden k none
    | .object _ => .blocked "object trap return requires descriptor evaluation"
    | _ => .done .typeError
  | .keys _ =>
    match v with
    | .object _ => .blocked "object trap return requires key evaluation"
    | _ => .done .typeError

theorem primitive_effect (strict v op h) :
    Reads h (primitive strict v op) (scalar strict h.target v op) := by
  cases op with
  | get => rfl
  | set k value _ =>
    dsimp only [Reads,primitive,bool,Flow.Plan.bind,effect,scalar]
    cases Properties.truthy v && !(Proxies.honorsWrite value (h.target.own k)) <;> rfl
  | has k =>
    dsimp only [Reads,primitive,bool,Flow.Plan.bind,effect,scalar]
    cases !Properties.truthy v && !(Proxies.honorsOwn h.target k none) <;> rfl
  | erase k _ =>
    dsimp only [Reads,primitive,bool,Flow.Plan.bind,effect,scalar]
    cases Properties.truthy v && !(Proxies.honorsOwn h.target k none) <;> rfl
  | define k d =>
    dsimp only [Reads,primitive,bool,Flow.Plan.bind,effect,scalar]
    cases Properties.truthy v && !(Integrity.Proxy.honorsDefine h.target k d) <;> rfl
  | extensible =>
    dsimp only [Reads,primitive,bool,Flow.Plan.bind,effect,scalar]
    cases Properties.truthy v == h.target.extensible <;> rfl
  | prevent =>
    dsimp only [Reads,primitive,bool,Flow.Plan.bind,effect,scalar]
    cases Properties.truthy v && h.target.extensible <;> rfl
  | own =>
    cases v with
    | primitive d => cases d <;> rfl
    | _ => rfl
  | keys => cases v <;> rfl

def checkResult (strict : Bool) (op : Operation) : Raw → Code ResultValue
  | .scalar v => primitive strict v op
  | .keys vs =>
    match op with
    | .keys enumerable => own enumerable vs
    | _ => .blocked "ownKeys result for another operation"
  | .own d =>
    match op with
    | .own k => hidden k d
    | _ => .blocked "descriptor result for another operation"

theorem checked (strict op raw h) :
    Reads h (checkResult strict op raw) (validate strict h.target op raw) := by
  cases raw with
  | scalar v => exact primitive_effect strict v op h
  | keys vs =>
    cases op with
    | keys b => exact own_effect b vs h
    | _ => rfl
  | own d => cases op <;> rfl

end JsProof.Test262.ProxyEffects.EffectsFlow
