import Test262JumpBlockBinding
import Test262JumpGroupBody

/-!
Keep numeric values and actual reads and writes separately. The body always leaves the temporary block scope, including after break or return. A following declaration is not evaluated on those paths.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.JumpBlock
open GeneratorMeta (unpack repack)
open JumpGroup (Atom successor)

inductive Name where
  | x | y | xx | yy
  deriving Lean.ToExpr, DecidableEq

structure Numbers where
  x : Nat := 0
  y : Nat := 0
  xx : Nat := 0
  yy : Nat := 0
  deriving Lean.ToExpr, DecidableEq

def Numbers.read (v : Numbers) : Name → Nat
  | .x => v.x
  | .y => v.y
  | .xx => v.xx
  | .yy => v.yy

def Numbers.put (v : Numbers) (n : Nat) : Name → Numbers
  | .x => {v with x := n}
  | .y => {v with y := n}
  | .xx => {v with xx := n}
  | .yy => {v with yy := n}

inductive Event where
  | read (key : Name) (n : Nat)
  | write (key : Name) (n : Nat)
  deriving DecidableEq

structure Store where
  scope : Scope
  data : Numbers := {}
  log : List Event := []
  another : Bool := false
  returned : Bool := false
  deriving DecidableEq

abbrev Act := TryFlow.Action Store Atom
abbrev Out := TryFlow.Outcome Store Atom

def Store.inspect (s : Store) (k : Name) :=
  {s with log := s.log ++ [Event.read k (s.data.read k)]}

def Store.set (s : Store) (k : Name) (n : Nat) :=
  {s with data := s.data.put n k,log := s.log ++ [Event.write k n]}

def initial (h : Home) (extension nested : Bool) : Store :=
  let s : Store := {scope := instantiate h extension}
  let start := (s.set .x 0).set .y 0
  if nested then (start.set .xx 0).set .yy 0 else start

def increase (k : Name) : Act := fun s => do
  let v := s.data.read k
  let w ← successor v
  pure (.normal (some (.number v)),(s.inspect k).set k w)

def set (k : Name) (n : Nat) (statement : Bool) : Act := fun s => do
  guard (n ≤ 2^53)
  pure (.normal (if statement then none else some (.number n)),s.set k n)

def maybeReturn (k : Name) (n : Nat) : Act := fun s => do
  guard (s.data.read k ≤ 2^53 ∧ n ≤ 2^53)
  let chosen : Act :=
    if s.data.read k = n then fun t => some (.returned .undef,t)
    else TryFlow.empty
  pure (TryFlow.restore .undef (← chosen (s.inspect k)))

def jump (target : Option String) : Act := fun s => some (.stop target none,s)

def follow (a b : Act) : Act := fun s => do
  let (r,t) ← a s
  match r with
  | .normal none => b t
  | .normal (some v) => pure (TryFlow.restore v (← b t))
  | other => pure (other,t)

theorem forwarding {a : Act} {s t r} (done : a s = some (r,t))
    (abrupt : r.normalExit = false) (b : Act) : follow a b s = some (r,t) := by
  rw [follow,done]
  cases r <;> first | rfl | cases abrupt

def declaration : Act := fun s => do
  let env ← s.scope.evaluate
  pure (.normal none,{s with scope := env})

def around (a : Act) : Act := fun s => do
  let (exit,t) ← a {s with scope := s.scope.enter}
  pure (exit,{t with scope := t.scope.leave})

theorem around_iff {a s out} : around a s = some out ↔
    ∃ r t, a {s with scope := s.scope.enter} = some (r,t) ∧
      out = (r,{t with scope := t.scope.leave}) := by
  constructor
  · intro h
    obtain ⟨⟨r,t⟩,hit,eq⟩ := unpack h
    exact ⟨r,t,hit,(Option.some.inj eq).symm⟩
  · rintro ⟨r,t,hit,rfl⟩
    exact repack hit rfl

theorem dead_declaration {a : Act} {s t : Store} {r}
    (done : a {s with scope := s.scope.enter} = some (r,t)) (abrupt : r.normalExit = false) :
    around (follow a declaration) s = some (r,{t with scope := t.scope.leave}) :=
  around_iff.mpr ⟨r,t,forwarding done abrupt declaration,rfl⟩

end JsProof.Test262.JumpBlock
