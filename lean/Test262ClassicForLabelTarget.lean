import Test262ClassicForLabelExact
import Test262ForOfSyntax

/-!
BreakableStatement handles unlabelled breaks and a surrounding
LabelledStatement handles only its own named breaks. Local continue
proceeds to the inner increment. Continue outer bypasses that increment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassicForLabel
open ClassicFor (Loop Execution Trace Final Tick skip)
open ForOf (Exit Scalar)
open JsProof.Values (Text)
open GeneratorMeta (ascii)

inductive Transfer where
  | resume
  | stop
  deriving Lean.ToExpr, DecidableEq

inductive Target where
  | nearest
  | nested
  | outer
  deriving Lean.ToExpr, DecidableEq

def Target.name : Target → Option String
  | .nearest => none
  | .nested => some "nested"
  | .outer => some "outer"

/-- The taken arm of the if statement performs UpdateEmpty with
undefined before the completion reaches the loop. -/
def jump (how : Transfer) (whereTo : Target) : Exit :=
  let raw := match how with
    | .resume => Exit.next whereTo.name none
    | .stop => Exit.stop whereTo.name none
  raw.fill (some .undef)

def discharge (label : Option String) (e : Exit) : Exit :=
  match e.finish with
  | .stop (some name) slot =>
    if label = some name then .normal slot else .stop (some name) slot
  | other => other

theorem local_resume (v : Scalar) :
    (jump .resume .nearest).continues ["nested"] = true ∧
    (jump .resume .nested).continues ["nested"] = true ∧
    (jump .resume .nearest).carried v = .undef ∧
    (jump .resume .nested).carried v = .undef := ⟨rfl,rfl,rfl,rfl⟩

theorem outer_resume :
    (jump .resume .outer).continues ["nested"] = false ∧
    discharge (some "nested") (jump .resume .outer) = jump .resume .outer ∧
    (jump .resume .outer).continues ["outer"] = true := ⟨rfl,rfl,rfl⟩

theorem stopping (t : Target) (name : String) :
    (jump .stop t).continues [name] = false ∧
    discharge (some "nested") (jump .stop t) =
      (if t = .outer then jump .stop .outer else .normal (some .undef)) ∧
    discharge (some "outer") (discharge (some "nested") (jump .stop t)) =
      .normal (some .undef) := by
  cases t <;> exact ⟨rfl,rfl,rfl⟩

structure State where
  i : Nat := 0
  j : Nat := 0
  text : Text := []
  writes : List Text := []
  deriving DecidableEq

def State.append (s : State) (digits : Text) : Exit × State :=
  let next := s.text ++ digits
  (.normal (some (.text next)),{s with text := next,writes := s.writes ++ [next]})

def State.reset (s : State) : State := {s with text := [],writes := s.writes ++ [[]]}

def State.outerNext (s : State) : State := {s with i := s.i+1}
def State.innerNext (s : State) : State := {s with j := s.j+1}

def digit (n : Nat) : Text := ascii (toString n)

def takeSingle (how : Transfer) (cut i : Nat) : Bool :=
  match how with
  | .resume => decide (i < cut)
  | .stop => decide (i > cut)

def takePair (how : Transfer) (cut i j : Nat) : Bool :=
  match how with
  | .resume => decide (i*j = cut)
  | .stop => decide (i*j ≥ cut)

def singleStep (how : Transfer) (cut : Nat) (s : State) : Exit × State :=
  if takeSingle how cut s.i then (jump how .nearest,s) else s.append (digit s.i)

def pairStep (how : Transfer) (cut : Nat) (t : Target) (s : State) : Exit × State :=
  if takePair how cut s.i s.j then (jump how t,s)
  else s.append (digit s.i ++ digit s.j)

def inner (how : Transfer) (cut : Nat) (t : Target) : Counter State :=
  ⟨fun s => {s with j := 0},fun s => s.i+1-s.j,pairStep how cut t,
    State.innerNext,["nested"]⟩

def deliver (a : Span State) := (discharge (some "nested") a.final.exit,a.final.state)

def row (how : Transfer) (cut : Nat) (t : Target) (s : State) : Exit × State :=
  deliver ((inner how cut t).run s)

end JsProof.Test262.ClassicForLabel
