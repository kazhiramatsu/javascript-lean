import Test262ProxyEffectsState

/-!
Proxy invariants inspect the target after Call. Reflect methods return booleans,
while delete and assignment can turn a false completion into a strict TypeError.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyEffects
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
abbrev ResultValue := Objects.Completion Data
abbrev Transition := ResultValue × World

def returned (v : V) : ResultValue := .normal (.scalar v)
def truth (b : Bool) : ResultValue := returned (flag b)

def deletion (strict reflect claim : Bool) : ResultValue :=
  if strict && !reflect && !claim then .typeError else truth claim

def assignment (strict reflect claim : Bool) (v : V) : ResultValue :=
  if reflect then truth claim
  else if strict && !claim then .typeError
  else returned v

def keys : List V → Option (List Key)
  | [] => some []
  | .primitive (.text s) :: rest => do return .string s :: (← keys rest)
  | .symbol i :: rest => do return .symbol i :: (← keys rest)
  | _ => none

def names (o : Object) (enumerable : Bool) : List Key → List Text
  | [] => []
  | .symbol _ :: rest => names o enumerable rest
  | .string s :: rest =>
    let tail := names o enumerable rest
    if !enumerable || (o.own (.string s)).any Descriptor.enumerable then s :: tail else tail

def ownKeys (o : Object) (enumerable : Bool) (vs : List V) : ResultValue :=
  match keys vs with
  | none => .typeError
  | some ks =>
    if Proxies.honorsKeys o ks then .normal (.names (names o enumerable ks)) else .typeError

def report (o : Object) (k : Key) (claim : Option Descriptor) : ResultValue :=
  if Proxies.honorsOwn o k claim then .normal (.own claim) else .typeError

def scalar (strict : Bool) (o : Object) (v : V) : Operation → Option ResultValue
  | .get k => some (if Proxies.honorsRead v (o.own k) then returned v else .typeError)
  | .set k value reflect =>
    let claim := Properties.truthy v
    if claim && !(Proxies.honorsWrite value (o.own k)) then some .typeError
    else some (assignment strict reflect claim value)
  | .has k =>
    let claim := Properties.truthy v
    if !claim && !(Proxies.honorsOwn o k none) then some .typeError else some (truth claim)
  | .erase k reflect =>
    let claim := Properties.truthy v
    if claim && !(Proxies.honorsOwn o k none) then some .typeError
    else some (deletion strict reflect claim)
  | .define k d =>
    let claim := Properties.truthy v
    if claim && !(Integrity.Proxy.honorsDefine o k d) then some .typeError else some (truth claim)
  | .extensible =>
    let claim := Properties.truthy v
    if claim == o.extensible then some (truth claim) else some .typeError
  | .prevent =>
    let claim := Properties.truthy v
    if claim && o.extensible then some .typeError else some (truth claim)
  | .own k =>
    match v with
    | .primitive .undef => some (report o k none)
    | .object _ => none
    | _ => some .typeError
  | .keys _ =>
    match v with
    | .object _ => none
    | _ => some .typeError

def validate (strict : Bool) (o : Object) (op : Operation) : Raw → Option ResultValue
  | .scalar v => scalar strict o v op
  | .keys vs =>
    match op with
    | .keys enumerable => some (ownKeys o enumerable vs)
    | _ => none
  | .own claim =>
    match op with
    | .own k => some (report o k claim)
    | _ => none

def invoke (s : World) (op : Operation) : Option Transition := do
  let (v,t) ← call s op
  let outcome ← validate s.strict t.target op v
  return (outcome,t)

inductive Invokes (s : World) (op : Operation) : Transition → Prop where
  | after : Called s op (v,t) → validate s.strict t.target op v = some outcome →
    Invokes s op (outcome,t)

theorem invoke_iff {s op out} : invoke s op = some out ↔ Invokes s op out := by
  rw [invoke]
  constructor
  · intro ok
    obtain ⟨⟨v,t⟩,ran,ok⟩ := unpack ok
    obtain ⟨value,checked,ok⟩ := unpack ok
    cases ok
    exact .after (call_iff.mp ran) checked
  · intro ran
    cases ran with
    | after hit checked =>
      refine repack (call_iff.mpr hit) ?_
      exact repack checked rfl
end JsProof.Test262.ProxyEffects
