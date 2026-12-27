import Test262ForOfScript

/-!
An increment precedes the explicit control transfer. Both statements
after an abrupt transfer and the statement following try are retained
as executable throws. Catch sees the state at the throw. Finally always
receives the state left by the preceding computation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf
inductive CounterEvent where
  | assign (value : Scalar)
  | increment (oldValue : Nat)
  | caught (reason : Fault)
  | finallyBlock
  deriving DecidableEq

structure Counters where
  current : Option Scalar := none
  i : Nat := 0
  events : List CounterEvent := []
  deriving DecidableEq

def Counters.log (s : Counters) (e : CounterEvent) :=
  {s with events := s.events ++ [e]}

def Counters.put (s : Counters) (v : Scalar) :=
  {s.log (.assign v) with current := some v}

def Counters.bump (s : Counters) :=
  {s.log (.increment s.i) with i := s.i+1}

/-- Sequence the next statement only if control remains normal. -/
def followed (x y : Exit) :=
  match x with
  | .normal slot => y.fill slot
  | other => other

inductive Act where
  | nothing
  | raise (error : Fault)
  | count (transfer : Exit) (trailing : Fault)
  deriving DecidableEq, Lean.ToExpr

def Act.run (s : Counters) : Act → Exit × Counters
  | .nothing => (blank,s)
  | .raise error => (.raised error,s)
  | .count e trailing =>
    let first := Exit.normal (some (.num s.i))
    (followed (followed first e) (.raised trailing),s.bump)

def handler (catchBody : Option Act) (out : Exit × Counters) : Exit × Counters :=
  match out.1,catchBody with
  | .raised e,some a => a.run (out.2.log (.caught e))
  | _,_ => out

def finallyExit (pending actual : Exit) : Exit :=
  match actual with
  | .normal _ => pending
  | other => other

def onExit (cleanup : Option Act) (out : Exit × Counters) : Exit × Counters :=
  match cleanup with
  | none => out
  | some a =>
    let (e,u) := a.run (out.2.log .finallyBlock)
    (finallyExit out.1 e,u)

inductive Region where
  | direct (a : Act)
  | guarded (attempt : Act) (recover cleanup : Option Act) (trailing : Fault)
  deriving DecidableEq, Lean.ToExpr

def Region.eval (s : Counters) : Region → Exit × Counters
  | .direct a => a.run s
  | .guarded attempt recover cleanup trailing =>
    let (e,t) := onExit cleanup (handler recover (attempt.run s))
    (followed (e.fill (some .undef)) (.raised trailing),t)

def Region.body (region : Region) : Body Counters :=
  fun value _ s => region.eval (s.put value)

theorem increment_break (s : Counters) (target trailing) :
    (Act.count (.stop target none) trailing).run s =
      (.stop target (some (.num s.i)),s.bump) := rfl

theorem handler_propagates (s : Counters) (a : Act) (x : Exit)
    (ordinary : ∀ err, x ≠ .raised err) :
    handler (some a) (x,s) = (x,s) := by
  cases x with
  | raised err => exact False.elim (ordinary err rfl)
  | _ => rfl

theorem finally_preserves {s t : Counters} {a v}
    (pending : Exit) (normal : Act.run (s.log .finallyBlock) a = (.normal v,t)) :
    onExit (some a) (pending,s) = (pending,t) := by
  change (finallyExit pending (Act.run (s.log .finallyBlock) a).1,
    (Act.run (s.log .finallyBlock) a).2) = _
  rw [normal]
  rfl

theorem finally_replaces {s t : Counters} {a e}
    (pending : Exit) (abrupt : ∀ slot, e ≠ .normal slot)
    (ran : Act.run (s.log .finallyBlock) a = (e,t)) :
    onExit (some a) (pending,s) = (e,t) := by
  change (finallyExit pending (Act.run (s.log .finallyBlock) a).1,
    (Act.run (s.log .finallyBlock) a).2) = _
  rw [ran]
  cases e with
  | normal slot => exact False.elim (abrupt slot rfl)
  | _ => rfl

theorem carried_into_catch (s : Counters) (value err target trailing poison) :
    let region := Region.guarded (.raise err)
      (some (.count (.next target none) trailing)) none poison
    let before := (s.put value).log (.caught err)
    region.body value (.start ⟨[],none,false⟩) s =
      (.next target (some (.num s.i)),before.bump) := rfl

end JsProof.Test262.ForOf
