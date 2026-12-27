import Test262PrivateScopeResolve
import ObjectRules

/-!
ECMA-262 (2025), 7.3.30–31. Dispatch uses the shared class slots. A
setter writes a public property on the actual private receiver. A throw
observation carries the operation that produced TypeError. An absent
public method is a separate outcome, never evidence of a failed brand
check. Host errors, harness throws and unsupported results cannot pass.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.PrivateScope
open Values Objects

inductive FunctionBody where
  | literal (result : Exit)
  | setter (returns : Bool)
  deriving Repr

abbrev Functions := List (ObjectId × FunctionBody)

def backing := Key.string (bytes "_v" |>.map Char.toNat)

-- This marker is never successful. The admitted syntax excludes all
-- public declarations of _v, including accessors.
def inert : Calls Memory := fun _ _ _ h => (.throwValue .undef,h)

def store (ret : Bool) (receiver : ObjectId) (v : Datum) (h : Store) : Option Computed := do
  let (.normal true,next) ←
    Objects.set inert h receiver backing (.primitive v) (.object receiver) h.nodes.length | none
  return (.normal (if ret then v else .undef),next)

theorem stored {ret receiver v h out} (ok : store ret receiver v h = some out) :
    Objects.Set inert h receiver backing (.primitive v) (.object receiver) h.nodes.length
      (.normal true,out.2) ∧ out.1 = .normal (if ret then v else .undef) := by
  rw [store] at ok
  obtain ⟨⟨status,next⟩,done,ok⟩ := splitBind ok
  cases status with
  | normal b =>
    cases b with
    | false => cases ok
    | true => cases ok; exact ⟨set_iff.mpr done,rfl⟩
  | _ => cases ok

def applyFn (fs : Functions) : Apply := fun id receiver v h => do
  match ← lookup id fs with
  | .literal (.constant d) => return (.normal d,h)
  | .literal .harness => return throwHarness h []
  | .setter ret => store ret receiver v h

theorem writes_receiver {fs h addr id ret v out}
    (slot : findSlot h addr = some (.setter id))
    (fn : lookup id fs = some (FunctionBody.setter ret))
    (ok : privateWrite (applyFn fs) h addr v = some out) :
    Objects.Set inert h addr.receiver backing (.primitive v) (.object addr.receiver)
      h.nodes.length (.normal true,out.2) ∧ out.1 = .normal v := by
  rw [privateWrite,slot] at ok
  change (applyFn fs id addr.receiver v h >>= fun next =>
    some (next.map (fun _ => v))) = some out at ok
  obtain ⟨⟨status,next⟩,done,ok⟩ := splitBind ok
  rw [applyFn,fn] at done
  change store ret addr.receiver v h = some (status,next) at done
  obtain ⟨wrote,returned⟩ := stored done
  change status = _ at returned
  cases returned
  cases ok
  exact ⟨wrote,rfl⟩

inductive Fault where
  | missingBrand | noGetter | noSetter | methodAssignment | notCallable | noPublicMethod
  deriving Repr, DecidableEq

inductive Reply where
  | value (d : Datum)
  | error (reason : Fault)
  deriving Repr, DecidableEq

def diagnose : Option Slot → Operation → Option Fault
  | none, _ => some .missingBrand
  | some (.setter _), .read | some (.setter _), .call => some .noGetter
  | some (.getter _), .write _ => some .noSetter
  | some (.method _), .write _ => some .methodAssignment
  | some (.field _), .call | some (.getter _), .call
  | some (.accessor ..), .call => some .notCallable
  | _, _ => none

def Request.raw (r : Request) (fs : Functions) (h : Store) : Option Computed :=
  match r.op with
  | .read => privateRead (applyFn fs) h r.address
  | .write v => privateWrite (applyFn fs) h r.address v
  | .call => privateCall (applyFn fs) h r.address .undef

def Request.execute (r : Request) (fs : Functions) (h : Store) : Option (Reply × Store) := do
  let (status,next) ← r.raw fs h
  match status with
  | .normal d => return (.value (if r.returns then d else .undef),next)
  | .throwValue _ => none
  | .typeError => do
    let f ← diagnose (findSlot h r.address) r.op
    return (.error f,next)

inductive Executed (r : Request) (fs : Functions) (h : Store) : Reply → Store → Prop where
  | normal : r.raw fs h = some (.normal d,next) →
      Executed r fs h (.value (if r.returns then d else .undef)) next
  | failed : r.raw fs h = some (.typeError,next) →
      diagnose (findSlot h r.address) r.op = some reason →
      Executed r fs h (.error reason) next

theorem executed {r : Request} {fs h status next}
    (ok : r.execute fs h = some (status,next)) : Executed r fs h status next := by
  rw [Request.execute] at ok
  obtain ⟨⟨out,after⟩,ran,ok⟩ := splitBind ok
  cases out with
  | normal d => cases ok; exact .normal ran
  | throwValue _ => cases ok
  | typeError =>
    change (diagnose (findSlot h r.address) r.op >>= fun f =>
      some (Reply.error f,after)) = some (status,next) at ok
    obtain ⟨f,reason,ok⟩ := splitBind ok
    cases ok
    exact .failed ran reason

theorem wrong_receiver {h} {r : Request} (missing : findSlot h r.address = none) (fs : Functions) :
    r.execute fs h = some (.error .missingBrand,h) := by
  have fail : r.raw fs h = some (.typeError,h) := by
    rw [Request.raw]
    cases r.op with
    | read => exact (wrong_brand _ h _ .undef missing).1
    | write v => exact (wrong_brand _ h _ v missing).2.1
    | call => exact (wrong_brand _ h _ .undef missing).2.2
  rw [Request.execute,fail,missing]
  rfl

theorem Executed.brand {r fs h next}
    (run : Executed r fs h (.error .missingBrand) next) :
    findSlot h r.address = none := by
  cases run with
  | failed _ why =>
    cases hit : findSlot h r.address with
    | none => rfl
    | some s =>
      rw [hit] at why
      generalize r.op = op at why
      cases op <;> cases s <;> cases why

theorem Executed.private_cause {r fs h next}
    (run : Executed r fs h (.error .noPublicMethod) next) : False := by
  cases run with
  | failed _ why =>
    cases hit : findSlot h r.address with
    | none => rw [hit] at why; cases why
    | some s =>
      rw [hit] at why
      generalize r.op = op at why
      cases op <;> cases s <;> cases why

theorem rejects_private_method_write {h addr id} (v : Datum) (ret : Bool) (fs : Functions)
    (method : findSlot h addr = some (.method id)) :
    (Request.mk addr (.write v) ret).execute fs h = some (.error .methodAssignment,h) := by
  have fail : (Request.mk addr (.write v) ret).raw fs h = some (.typeError,h) :=
    (method_readonly _ _ _ _ _ method).1
  rw [Request.execute,fail]
  change (diagnose (findSlot h addr) (.write v) >>= fun f =>
    some (Reply.error f,h)) = _
  rw [method]
  rfl
end JsProof.Test262.Classes.PrivateScope
