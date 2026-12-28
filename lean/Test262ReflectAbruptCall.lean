import Test262ReflectAbruptRealm
import ObjectReflectOrdinary

/-! Conversion and dispatch are separate. Only ordinary object keys
with a represented string-conversion method are admitted. A missing
Object.prototype.toString must not manufacture a synthetic TypeError.
Proxy receivers of ordinary writes and proxy descriptor sources are
outside this projection. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.ReflectAbrupt
open Objects
open Objects.Reflection (Method Action)

def conversion : Conversion.Operations State where
  get h i k := do
    guard (ordinary h i)
    if k != .symbol primitiveHook then
      let some _ ← search h i k h.nodes.length | none
    get calls h i k (.object i) h.nodes.length
  callable h v := match v with
    | .object f => known h f
    | _ => false
  call h f receiver args := match f with
    | .object i => invoke h i receiver args
    | _ => none

def safeKey : Key → Bool
  | .symbol _ => true
  | .string s => DescriptorScripts.ordinaryName s

def available (h : Store) : Action → Bool
  | .write k _ r => safeKey k && plain h r
  | .read k _ | .has k => safeKey k
  | _ => true

def dispatch (h : Store) (i : ObjectId) (a : Action) : Option Reply :=
  match live h i with
  | .ordinary => do
    guard (available h a)
    Reflection.ordinary root calls h i a
  | .live target handler => Reflection.Trap.run root calls invoke h target handler a
  | .revoked => some (.typeError,h)

def Dispatched (h : Store) (i : ObjectId) (a : Action) (out : Reply) : Prop :=
  match live h i with
  | .ordinary => available h a = true ∧ Reflection.Performed root calls h i a out
  | .live target handler => Reflection.Trap.Trapped root calls invoke h target handler a out
  | .revoked => out = (.typeError,h)

theorem dispatch_iff {h : Store} {i : ObjectId} {a : Action} {out : Reply} :
    dispatch h i a = some out ↔ Dispatched h i a out := by
  unfold dispatch Dispatched
  cases live h i with
  | ordinary => exact DescriptorScripts.guard_then.trans (and_congr Iff.rfl Reflection.performed_iff)
  | live => exact Reflection.Trap.run_iff
  | revoked => exact ⟨fun eq => (Option.some.inj eq).symm,fun eq => congrArg some eq.symm⟩

def ops : Reflection.Ops State :=
  ⟨conversion,primitiveHook,DescriptorScripts.primitiveText,⟨calls,known⟩,dispatch⟩

def supported (h : Store) (m : Method) (args : List V) : Bool :=
  match m,args with
  | .define,_::_::attrs::_ => plain h attrs
  | _,_ => true

def handles (expected : Expected) (out : Reply) : Option Store := do
  let (tag,h) := out
  guard (!h.extra.invalid)
  match expected,tag with
  | .typeError,.typeError => return h
  | .testError,.throwValue (.object i) =>
    let o ← h.node i
    guard (decide (o.prototype = some errorProto))
    return h
  | _,_ => none

def Caught (expected : Expected) (out : Reply) (h : Store) :=
  h.extra.invalid = false ∧ match expected with
    | .typeError => out = (.typeError,h)
    | .testError => ∃ i o, out = (.throwValue (.object i),h) ∧ h.node i = some o ∧
        o.prototype = some errorProto

theorem handled {expected : Expected} {out : Reply} {h : Store} (ok : handles expected out = some h) :
    Caught expected out h := by
  obtain ⟨tag,t⟩ := out
  obtain ⟨clean,rest⟩ := DescriptorScripts.guard_then.mp ok
  have valid := (Bool.not_eq_true' _).mp clean
  cases expected with
  | typeError =>
    cases tag with
    | typeError => cases rest;exact ⟨valid,rfl⟩
    | _ => cases rest
  | testError =>
    cases tag with
    | throwValue value =>
      cases value with
      | object i =>
        obtain ⟨o,found,checked⟩ := Assign.bind_some_iff.mp rest
        obtain ⟨same,done⟩ := DescriptorScripts.guard_then.mp checked
        cases done
        exact ⟨valid,i,o,rfl,found,of_decide_eq_true same⟩
      | _ => cases rest
    | _ => cases rest

def test (h : Store) (expected : Expected) (m : Method) (args : List Argument) :
    Option Store := do
  let (target::vs,s) ← evaluate h args | none
  guard (supported s m (target::vs))
  let out ← Reflection.run ops s m target vs
  handles expected out

def Tested (h : Store) (expected : Expected) (m : Method) (args : List Argument) (t : Store) :=
  ∃ target vs s out, Evaluated h args (target::vs) s ∧
    supported s m (target::vs) = true ∧ Reflection.Executes ops s m target vs out ∧
      Caught expected out t

theorem tested {h t : Store} {expected : Expected} {m : Method} {args : List Argument}
    (ok : test h expected m args = some t) : Tested h expected m args t := by
  obtain ⟨⟨vs,s⟩,done,checked⟩ := Assign.bind_some_iff.mp ok
  cases vs with
  | nil => cases checked
  | cons target rest =>
    obtain ⟨allowed,restOfCall⟩ := DescriptorScripts.guard_then.mp checked
    obtain ⟨out,executed,result⟩ := Assign.bind_some_iff.mp restOfCall
    exact ⟨target,rest,s,out,evaluated_iff.mp done,allowed,Reflection.run_iff.mp executed,handled result⟩

end JsProof.Test262.ReflectAbrupt
