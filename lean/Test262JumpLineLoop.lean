import Test262JumpCatchRoute

/-!
TryLoop machines for the nested var loops. When a line terminator separates the jump from a name, the remaining expression is an unbound read after an abrupt completion. The surrounding block starts the nested label set anew.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.JumpLine
open GeneratorMeta (V)
open TryFlow (withLabel)

inductive Site where
  | one | two | three | four
  deriving Lean.ToExpr, DecidableEq

def Site.suffix : Site → String
  | .one => "1"
  | .two => "2"
  | .three => "3"
  | .four => "4"

def Site.outer (site : Site) := "FOR" ++ site.suffix
def Site.inner (site : Site) (again : Bool) :=
  if again then site.outer ++ "NESTED" else "LABEL" ++ site.suffix

theorem distinct (site : Site) (again : Bool) : site.inner again ≠ site.outer := by
  cases site <;> cases again <;> decide

structure State where
  i : Nat := 0
  j : Option Nat := none
  reads : Nat := 0
  deriving DecidableEq

abbrev Action := TryFlow.Action State V
abbrev Outcome := TryFlow.Outcome State V

def transfer (again : Bool) (target : Option String) : TryFlow.Result V :=
  if again then .next target none else .stop target none

def thenDo (a b : Action) : Action := fun s => do
  let (r,t) ← a s
  match r with
  | .normal none => b t
  | .normal (some x) => pure (TryFlow.restore x (← b t))
  | other => pure (other,t)

def unreachable : Action := fun s => some (.thrown (.object 0),{s with reads := s.reads+1})

def abrupt (again : Bool) (target : Option String) : Action := fun s =>
  some (transfer again target,s)

def jump (again : Bool) (site : Site) (newline : Bool) : Action :=
  if newline then thenDo (abrupt again none) unreachable
  else abrupt again (some site.outer)

theorem inserted (again : Bool) (site : Site) (s : State) :
    jump again site true s = some (transfer again none,s) := by
  cases again <;> rfl

theorem same_line (again : Bool) (site : Site) (s : State) :
    jump again site false s = some (transfer again (some site.outer),s) := rfl

/-- The post-tested loop is the inner do for break. The pre-tested loop
is the separate empty while statement after the inner for for continue. -/
def zero (body : Action) (labels : List String) : TryLoop.Loop State V :=
  ⟨fun _ => some false,TryLoop.adapt labels body,some⟩

def deadWhile : Action := (zero TryFlow.empty []).run 1 true .undef

theorem zero_pre (s : State) : deadWhile s = some (.normal (some .undef),s) := rfl

def readIndex (inner : Bool) (s : State) : Option Nat :=
  if inner then s.j else some s.i

def writeIndex (inner : Bool) (n : Nat) (s : State) :=
  if inner then {s with j := some n} else {s with i := n}

def forLoop (inner : Bool) (body : Action) (labels : List String) : TryLoop.Loop State V :=
  ⟨fun s => do pure (decide ((← readIndex inner s) < 2)),
    TryLoop.adapt labels body,
    fun s => do pure (writeIndex inner ((← readIndex inner s)+1) s)⟩

def counted (inner : Bool) (body : Action) : TryFlow.LabelledAction State V :=
  fun labels s => (forLoop inner body labels).run 2 true .undef (writeIndex inner 1 s)

def nested (again : Bool) (site : Site) (newline : Bool) : Action :=
  let entry := jump again site newline
  if again then
    thenDo (withLabel (site.inner again) (counted true entry) []) deadWhile
  else withLabel (site.inner again) (fun ls => (zero entry ls).run 1 false .undef) []

def run (again : Bool) (site : Site) (newline : Bool) : Action :=
  withLabel site.outer (counted false (nested again site newline)) []

end JsProof.Test262.JumpLine
