import Test262ProxyOriginSetup
import ObjectToDescriptor

/-!
ECMA-262 (2025) §10.5. Only observed reductions are executable here. A missing
case yields none. Each TypeError path needs an explicit cause. A thrown harness
exception belongs to the handler realm. Built-in allocations use the caller.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProxyOrigin
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
inductive Cause where
  | revoked | notCallable | badResult | incompatible | callback
  deriving Repr, DecidableEq

def Cause.kind : Cause → ErrorKind
  | .callback => .testError
  | _ => .typeError

inductive Decision where
  | raised (cause : Cause)
  | arguments
  | accepted
  deriving Repr

structure Effect where
  method : Method
  decision : Decision
  capture : Option Fields := none
  deriving Repr

def Effect.origin (e : Effect) (caller handler : Nat) : Nat :=
  match e.decision with
  | .raised .callback => handler
  | _ => caller

def Effect.commit (e : Effect) (caller : Nat) (s : World) : World :=
  match e.capture with
  | none => s
  | some d => {s with saved := some (caller,d)}

def invalidIf (bad : Bool) (cause : Cause) : Option Cause :=
  if bad then some cause else none

def incompatible (ok : Bool) : Option Cause :=
  invalidIf (!ok) .incompatible

def rejectPrimitive (o : Object) (v : V) : Request → Option Cause
  | .construct | .keys => some .badResult
  | .getPrototypeOf =>
    match v with
    | .primitive .null => incompatible (o.extensible || o.prototype.isNone)
    | _ => some .badResult
  | .isExtensible => incompatible (Properties.truthy v == o.extensible)
  | .preventExtensions => incompatible (!(Properties.truthy v) || !o.extensible)
  | .own k =>
    match v with
    | .primitive .undef => incompatible (Proxies.honorsOwn o k none)
    | _ => some .badResult
  | .define k d =>
    incompatible (!(Properties.truthy v) || Integrity.Proxy.honorsDefine o k d)
  | .read k => incompatible (Proxies.honorsRead v (o.own k))
  | .write k x =>
    incompatible (!(Properties.truthy v) || Proxies.honorsWrite x (o.own k))
  | .has k => incompatible (Properties.truthy v || Proxies.honorsOwn o k none)
  | .delete k => incompatible (!(Properties.truthy v) || Proxies.honorsOwn o k none)
  | .apply _ | .setPrototypeOf => none

def primitiveResult (o : Object) (op : Request) (v : V) : Option Effect := do
  match v with
  | .object _ => none
  | _ => return ⟨op.method,.raised (← rejectPrimitive o v op),none⟩

-- The formal lookup here is by index, independently of the variable names.
-- Only the array of caller arguments or the freshly materialized descriptor
-- can be used by the observed success operations.
def call (o : Object) (op : Request) : Body → Option Effect
  | .raises => some ⟨op.method,.raised .callback,none⟩
  | .returns v => primitiveResult o op v
  | .targetProperty => do
    let .own k := op | none
    let some (.data v ..) := o.own k | none
    primitiveResult o op v
  | .actual i =>
    match op,i with
    | .apply _,2 => some ⟨.apply,.arguments,none⟩
    | .construct,1 => some ⟨.construct,.arguments,none⟩
    | _,_ => none
  | .capture i =>
    match op,i with
    | .define k d,2 =>
      let outcome := if Integrity.Proxy.honorsDefine o k d then Decision.accepted
        else Decision.raised .incompatible
      some ⟨.defineProperty,outcome,some d⟩
    | _,_ => none

def finish (o : Object) : Choice → Option Effect
  | .revoked m => some ⟨m,.raised .revoked,none⟩
  | .invalid m => some ⟨m,.raised .notCallable,none⟩
  | .trap op body => call o op body

def invoke (s : World) (op : Request) : Option Effect := do
  finish s.target (← resolve s op)

inductive Results (o : Object) : Choice → Effect → Prop where
  | revoked : Results o (.revoked m) ⟨m,.raised .revoked,none⟩
  | invalid : Results o (.invalid m) ⟨m,.raised .notCallable,none⟩
  | called : call o op body = some e → Results o (.trap op body) e

theorem finish_iff {o c e} : finish o c = some e ↔ Results o c e := by
  constructor
  · cases c with
    | revoked => intro ok; cases ok; exact .revoked
    | invalid => intro ok; cases ok; exact .invalid
    | trap => intro ok; exact .called ok
  · intro ok
    cases ok with
    | revoked | invalid => rfl
    | called hit => exact hit

def Invokes (s : World) (op : Request) (e : Effect) : Prop :=
  ∃ c, Resolves s op c ∧ Results s.target c e

theorem invoke_iff {s op e} : invoke s op = some e ↔ Invokes s op e := by
  rw [invoke]
  constructor
  · intro ok
    obtain ⟨c,how,endState⟩ := unpack ok
    exact ⟨c,resolve_iff.mp how,finish_iff.mp endState⟩
  · rintro ⟨_,how,endState⟩
    exact repack (resolve_iff.mpr how) (finish_iff.mpr endState)
end JsProof.Test262.ProxyOrigin
