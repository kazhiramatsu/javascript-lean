import Test262ArgumentProbe

/-! Optional caller behavior in two non-strict functions. Read the
callee of the current arguments object first. Both caller reads happen
before the re-entry, with the same two frames on the stack. The projected
host extension is stable and has no effects on the captured binding.
A restricted inherited accessor is a distinct, abrupt outcome. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000

namespace JsProof.Test262.LegacyCaller
open Objects DescriptorScripts

inductive Host where
  | active
  | missing
  | restricted
  deriving Repr

inductive Form where
  | reference
  | detached
  deriving Lean.ToExpr, Repr

structure Program where
  form : Form
  beginValue : Bool
  fallback : Bool
  supplied : Bool
  onReturn : Bool
  deriving Lean.ToExpr, Repr

inductive Role where
  | outer
  | inner
  deriving DecidableEq, Repr

inductive Answer where
  | parent (fn : Role)
  | absent
  | typeError
  deriving Repr

def Host.caller (h : Host) : List Role → Role → Answer
  | current::parent::_,f =>
    if current = f then
      match h with
      | .active => .parent parent
      | .missing => .absent
      | .restricted => .typeError
    else .absent
  | _,_ => .absent

def query (h : Host) (strict : Bool) : Answer :=
  match ArgumentProbes.read (ArgumentProbes.activation strict []) ArgumentProbes.arg
      ArgumentScripts.calleeKey with
  | some (.normal (.object f),_) =>
    if f == ArgumentProbes.fn then h.caller [.inner,.outer] .inner else .typeError
  | _ => .typeError

inductive Receiver where
  | callee
  | bare
  deriving Repr

def Form.receiver : Form → Receiver
  | .reference => .callee
  | .detached => .bare

structure Trace where
  reads : Nat
  reentry : Option Receiver
  stack : List Role
  called : Bool
  deriving Repr

-- The formal in the first invocation is undefined. The subsequent
-- call must take the base case, which reads no receiver properties.
def reenter (p : Program) (r : Receiver) : Option Trace :=
  if p.supplied then some ⟨2,some r,[.outer,.inner,.outer],p.onReturn⟩ else none

def run (h : Host) (strict : Bool) (p : Program) : Option Trace :=
  match query h strict with
  | .typeError => none
  | .absent => some ⟨1,none,[.inner,.outer],p.fallback⟩
  | .parent _ =>
    match query h strict with
    | .parent .outer => reenter p p.form.receiver
    | _ => none

def checkOne (h : Host) (strict : Bool) (p : Program) : Bool :=
  !p.beginValue && (run h strict p).any Trace.called

def accepts (strict : Bool) (p : Program) : Bool :=
  checkOne .active strict p && checkOne .missing strict p

def check (m : Modes) (helper : Bool) (p : Program) : Bool :=
  !helper && (!m.includes false || accepts false p) && (!m.includes true || accepts true p)

end JsProof.Test262.LegacyCaller
