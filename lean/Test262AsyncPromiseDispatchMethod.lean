import Test262AsyncPromiseDispatchSyntax

/-!
ECMA-262 (2025) §§10.1.8, 10.4.1, 20.2.3.2–3, 27.2.4.1.1.
The class body is empty. Both saved resolve methods are captured before
either replacement. Only the selected constructor is read at call time.
JSCERT.md records the ES5 call and bind rules and the modern differences.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseDispatch
inductive Intrinsic where
  | resolve | andThen
  deriving Repr, DecidableEq

structure Frame (ρ α : Type) where
  target : Intrinsic
  receiver : ρ
  args : List α
  deriving Repr, DecidableEq

variable {ρ α : Type}

/-- The receiver of a bound function call is immaterial. The target,
the original receiver and the initial arguments were captured earlier. -/
def Frame.enter (bound : Frame ρ α) (_ : Option ρ) (supplied : List α) : Frame ρ α :=
  {bound with args := bound.args ++ supplied}

theorem Frame.call_eq (bound : Frame ρ α) (offered : Option ρ) (supplied : List α) :
    bound.enter offered supplied = ⟨bound.target,bound.receiver,bound.args ++ supplied⟩ := rfl

theorem Frame.receiver_fixed (bound : Frame ρ α) (left right : Option ρ) (args : List α) :
    bound.enter left args = bound.enter right args := rfl

theorem Frame.no_prefix (fn : Intrinsic) (bound : ρ) (offered : Option ρ) (args : List α) :
    Frame.enter ⟨fn,bound,[]⟩ offered args = ⟨fn,bound,args⟩ := rfl

def explicitCall (receiver : Owner) (args : List α) : Owner × List α := (receiver,args)

def Target.enter (target : Target) (argument : α) : Owner × List α :=
  match target with
  | .direct => (.native,[argument])
  | .explicit receiver => explicitCall receiver [argument]

theorem explicit_receiver (c : Owner) (argument : α) :
    Target.enter (.explicit c) argument = (c,[argument]) := rfl

def Target.owner (target : Target) := (target.enter ()).1

theorem Target.single (target : Target) (argument : α) :
    target.enter argument = (target.owner,[argument]) := by cases target <;> rfl

abbrev Bound := Frame Owner Argument

inductive Method where
  | builtin
  | counted (bound : Bound)
  | inspect (bound : Bound) (expected : Nat)
  deriving Repr, DecidableEq

structure Descriptor where
  action : Method
  getter : Bool := false
  deriving Repr, DecidableEq

structure Methods where
  base : Descriptor := {action := .builtin}
  subclass : Option Descriptor := none
  deriving Repr, DecidableEq

def Methods.read (m : Methods) : Owner → Descriptor
  | .native => m.base
  | .custom => m.subclass.getD m.base

def Methods.capture (m : Methods) (owner : Owner) : Option Bound := do
  let .builtin := (m.read owner).action | none
  return ⟨.resolve,owner,[]⟩

def install (setup : Setup) : Option Methods := do
  let start : Methods := {}
  let base ← start.capture .native
  match setup with
  | .numbered sub _ =>
    let updated : Descriptor := {action := .counted base}
    if sub then
      let custom ← start.capture .custom
      let own : Methods := {start with subclass := some {action := .counted custom}}
      return {own with base := updated}
    else return {base := updated}
  | .getter _ => return {base := ⟨.counted base,true⟩}
  | .resolveProbe _ n => return {base := {action := .inspect base n}}
  | .thenProbe _ _ | .forEach _ => return start

theorem inherited (m : Methods) (missing : m.subclass = none) :
    m.read .custom = m.read .native := by
  change m.subclass.getD m.base = m.base
  rw [missing]
  rfl

theorem own_precedes (m : Methods) (d replacement : Descriptor) (own : m.subclass = some d) :
    ({m with base := replacement} : Methods).read .custom = d := by
  change m.subclass.getD replacement = d
  rw [own]
  rfl

theorem captured_before_write (values : List Nat) :
    ∃ m b d, ({} : Methods).capture .native = some b ∧
      ({} : Methods).capture .custom = some d ∧
      install (.numbered true values) = some m ∧
      (m.read .native).action = .counted b ∧ (m.read .custom).action = .counted d ∧
      b.target = d.target ∧ b.receiver = .native ∧ d.receiver = .custom ∧ b ≠ d := by
  let b : Bound := ⟨.resolve,.native,[]⟩
  let d : Bound := ⟨.resolve,.custom,[]⟩
  let m : Methods := ⟨⟨.counted b,false⟩,some ⟨.counted d,false⟩⟩
  refine ⟨m,b,d,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro eq
  have impossible : Owner.native = Owner.custom := congrArg Frame.receiver eq
  cases impossible

structure Cached where
  receiver : Owner
  descriptor : Descriptor
  deriving Repr, DecidableEq

def canSelect : Setup → Owner → Bool
  | .numbered true _,_ => true
  | _,.native => true
  | _,.custom => false

def cache (setup : Setup) (target : Target) : Option Cached := do
  guard (canSelect setup target.owner)
  let m ← install setup
  return ⟨target.owner,m.read target.owner⟩

def Cached.initial (c : Cached) (before : Counts := {}) : Counts :=
  {before with gets := before.gets + c.descriptor.getter.toNat}

def Cached.wrapper (c : Cached) : Option Owner :=
  match c.descriptor.action with
  | .counted bound => some bound.receiver
  | _ => none

def Cached.delegate (c : Cached) (x : Argument) : Bound :=
  match c.descriptor.action with
  | .builtin => ⟨.resolve,c.receiver,[x]⟩
  | .counted b | .inspect b _ => b.enter none [x]

theorem cached_forwards {s : Setup} {target : Target} {c : Cached} (hit : cache s target = some c)
    (x : Argument) : c.delegate x = ⟨.resolve,target.owner,[x]⟩ := by
  cases target with
  | direct =>
    cases s with
    | numbered sub values => cases sub <;> cases hit <;> rfl
    | _ => cases hit; rfl
  | explicit who =>
    cases who <;> cases s with
    | numbered sub values => cases sub <;> cases hit <;> rfl
    | _ => cases hit <;> rfl

theorem counted_getter (xs : List Nat) (before : Counts) :
    ∃ c, cache (.getter xs) .direct = some c ∧
      (c.initial before).gets = before.gets + 1 ∧ c.wrapper = some .native :=
  ⟨⟨.native,⟨.counted ⟨.resolve,.native,[]⟩,true⟩⟩,rfl,rfl,rfl⟩

end JsProof.Test262.AsyncPromiseDispatch
