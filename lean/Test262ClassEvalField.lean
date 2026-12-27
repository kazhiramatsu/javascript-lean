import Test262ClassEvalExecute

/-!
A single fresh receiver is observed. The initializer either stores the
result of eval, including a function-valued result, or stores an outer
arrow that has not yet reached eval. A discarded method return and a
read of a missing public key both yield undefined. Calling a missing
public key yields TypeError, never SyntaxError.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.FieldEval
open Values Objects

inductive Slot where
  | stored (value : Product)
  | deferred
  deriving Repr

def discard (_ : α) : Product := .data .undef

def Product.datum : Product → Option Datum
  | .data d => some d
  | .closure .. => none

def Slot.datum : Slot → Option Datum
  | .stored v => v.datum
  | .deferred => none

def initField (s : Setup) (p : Payload) : Option (Reply p Slot) :=
  match p.position with
  | .field => do return (← perform s p .field).map Slot.stored
  | _ => some (.normal .deferred false)

def later (s : Setup) (p : Payload) (site : Point) (b : Bool) :
    Option (Reply p Product) := do
  -- There is exactly one invocation of any deferred initializer.
  guard (!b)
  let out ← perform s p site
  match p.position with
  | .field => none
  | .thunk | .nested true => return out
  | .nested false => return out.map discard
  | .bindAndCall =>
    out.bind fun fn flag => do return (← fn.call s p flag).map discard

def Slot.invoke (cell : Slot) (s : Setup) (p : Payload) (site : Point) (flag : Bool) :
    Option (Reply p Product) :=
  match cell with
  | .stored v => v.call s p flag
  | .deferred => later s p site flag

def finishConstruction (s : Setup) (c : Class) (cell : Slot) (flag : Bool) :
    Option (Reply c.init Slot) :=
  match c.gate with
  | .constructor => do
    let out ← cell.invoke s c.init .constructor flag
    return out.map (fun _ => cell)
  | _ => some (.normal cell flag)

def construct (s : Setup) (c : Class) : Option (Reply c.init Slot) := do
  let init ← initField s c.init
  init.bind (finishConstruction s c)

def Slot.read (slot : Slot) (p : Payload) (flag : Bool) : Reply p (Option Datum) :=
  .normal slot.datum flag

def publicCall (s : Setup) (c : Class) (cell : Slot) (flag : Bool) :
    Option (Reply c.init (Option Datum)) := do
  if !c.hidden then
    return (← cell.invoke s c.init .publicCall flag).map Product.datum
  match c.gate with
  | .method false true => return cell.read c.init flag
  | .method false false => none
  | .method true returns =>
    let out ← cell.invoke s c.init .method flag
    return out.map (fun v => if returns then v.datum else some .undef)
  | _ => return .typeError flag

def inspect (s : Setup) (c : Class) (cell : Slot) (flag : Bool) :
    Selection → Option (Reply c.init (Option Datum))
  | .object => some (.normal none flag)
  | .read =>
    if !c.hidden then some (cell.read c.init flag)
    else match c.gate with
      | .method .. => some (.normal none flag)
      | _ => some (.normal (some .undef) flag)
  | .call => publicCall s c cell flag

structure Trace (p : Payload) where
  before : Bool
  last : Reply p (Option Datum)

def Program.run (p : Program) : Option (Trace p.decl.init) := do
  let created ← construct p.setup p.decl
  let out ← created.bind (fun slot flag => inspect p.setup p.decl slot flag p.driver.select)
  return ⟨created.flag,out⟩

theorem field_first {s c cell flag} (ok : construct s c = some (.normal cell flag)) :
    ∃ slot b, initField s c.init = some (.normal slot b) ∧
      finishConstruction s c slot b = some (.normal cell flag) := by
  rw [construct] at ok
  obtain ⟨out,init,ok⟩ := splitBind ok
  cases out with
  | normal slot b => exact ⟨slot,b,init,ok⟩
  | _ => cases ok

theorem delayed {s : Setup} {c : Class}
    (laterEval : c.init.position ≠ .field)
    (noCtor : c.gate ≠ .constructor) :
    construct s c = some (.normal .deferred false) := by
  have init : initField s c.init = some (.normal .deferred false) := by
    rw [initField]
    cases pos : c.init.position with
    | field => exact False.elim (laterEval pos)
    | _ => rfl
  rw [construct,init]
  change finishConstruction s c .deferred false = _
  rw [finishConstruction]
  cases kind : c.gate with
  | constructor => exact False.elim (noCtor kind)
  | _ => rfl

theorem before_access {p : Program} {why}
    (immediate : p.decl.init.position = .field)
    (bad : Violation p.decl.init.context p.decl.init.code why) :
    p.run = some ⟨false,.syntaxError .field why bad⟩ := by
  obtain ⟨result,failed,rejected⟩ := (perform_error (setup := p.setup) (site := .field)
    (p := p.decl.init) (why := why)).mpr bad
  cases result with
  | syntaxError phase feature witness =>
    cases rejected
    have init : initField p.setup p.decl.init = some (.syntaxError .field why bad) := by
      rw [initField,immediate]
      change (perform p.setup p.decl.init .field >>= fun out =>
        some (out.map Slot.stored)) = _
      rw [failed]
      rfl
    rw [Program.run,construct,init]
    rfl
  | _ => cases rejected

theorem absent_method {s cell b} {c : Class}
    (hidden : c.hidden = true) (noMethod : c.gate = .none) :
    publicCall s c cell b = some (.typeError b) := by
  rw [publicCall,hidden,noMethod]
  rfl

theorem hidden_read {s cell b} {c : Class}
    (hidden : c.hidden = true) (noMethod : c.gate = .none) :
    inspect s c cell b .read = some (.normal (some .undef) b) := by
  rw [inspect,hidden,noMethod]
  rfl
end JsProof.Test262.Classes.FieldEval
