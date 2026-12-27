import Test262CompletionsValue
import Test262ScopeEvalInstantiation

/-!
Eval declaration records in the closed fragment. There are no reads
of free user variables. A lexical-only Script and strict direct eval
each get a fresh record. Sloppy eval of a var or hoistable declaration
retains its caller's global bindings. Later writes shadow earlier
entries in the persistent list. Only lookup is observable.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Completions
inductive Flavor where
  | ordinary | generator | asyncFunction | classExpr
  deriving DecidableEq, Lean.ToExpr

inductive Cell where
  | uninitialized
  | data (value : Scalar)
  | closure (form : Flavor) (identity : Nat)
  deriving DecidableEq

abbrev Env := List (String × Cell)

def lookup (x : String) : Env → Option Cell
  | [] => none
  | (y,value) :: rest => if y = x then some value else lookup x rest

inductive Event where
  | reserve (name : String) (initial : Cell)
  | write (name : String) (value : Cell)
  | choose (b : Bool)
  | iterate (v : Scalar)
  | test (b : Bool)
  | close
  | branch (key : Option Scalar)
  | caught (reason : Scalar)
  | finallyBlock
  deriving DecidableEq

structure World where
  globals : Env := []
  serial : Nat := 0
  deriving DecidableEq

structure State where
  env : Env := []
  serial : Nat := 0
  log : List Event := []
  deriving DecidableEq

abbrev Result := Option (Completion × State)
abbrev Action := State → Result

def isolated (strict lexical : Bool) : Bool :=
  lexical || decide (ScopeEval.instantiate strict [] "" = .isolated)

def World.enter (w : World) (strict lexical : Bool) : State :=
  ⟨if isolated strict lexical then [] else w.globals,w.serial,[]⟩

def World.leave (w : World) (strict lexical : Bool) (s : State) : World :=
  ⟨if isolated strict lexical then w.globals else s.env,s.serial⟩

theorem isolated_iff (strict lexical : Bool) :
    isolated strict lexical = true ↔ strict = true ∨ lexical = true := by
  cases strict <;> cases lexical <;> decide

theorem private_environment (w : World) (s : State) (strict lexical : Bool)
    (privateNames : strict = true ∨ lexical = true) :
    (w.enter strict lexical).env = [] ∧
    (w.leave strict lexical s).globals = w.globals := by
  rw [World.enter,World.leave,(isolated_iff _ _).mpr privateNames]
  exact ⟨rfl,rfl⟩

theorem caller_environment (w : World) (s : State) :
    (w.enter false false).env = w.globals ∧
    (w.leave false false s).globals = s.env := ⟨rfl,rfl⟩

def State.emit (s : State) (e : Event) := {s with log := s.log ++ [e]}

def State.install (s : State) (x : String) (v : Cell) : State :=
  {s with env := (x,v)::s.env,log := s.log ++ [.write x v]}

def State.reserve (s : State) (x : String) (lexical : Bool) : Option State :=
  match lookup x s.env with
  | some _ => if lexical then none else some s
  | none =>
    let initial := if lexical then Cell.uninitialized else .data .undef
    some {s with env := (x,initial)::s.env,log := s.log ++ [.reserve x initial]}

def State.read (s : State) (x : String) : Option Scalar :=
  match lookup x s.env with
  | some (.data v) => some v
  | _ => none

def State.write (s : State) (x : String) (v : Scalar) : Option State := do
  guard (lookup x s.env).isSome
  return s.install x (.data v)

theorem installed (s : State) (x : String) (v : Cell) :
    lookup x (s.install x v).env = some v := by
  change lookup x ((x,v) :: s.env) = _
  rw [lookup,ite_eq_left rfl]

theorem other_name (s : State) {x y : String} (v : Cell) (different : x ≠ y) :
    lookup y (s.install x v).env = lookup y s.env := by
  change lookup y ((x,v) :: s.env) = _
  rw [lookup,ite_eq_right different]

theorem write_read {s t : State} {x v} (write : s.write x v = some t) :
    t.read x = some v ∧ t.log = s.log ++ [.write x (.data v)] := by
  unfold State.write at write
  cases present : (lookup x s.env).isSome with
  | false =>
    rw [present] at write
    cases write
  | true =>
    rw [present] at write
    cases write
    constructor
    · rw [State.read,installed]
    · rfl

def State.declare (s : State) (x : String) (k : Flavor) : State :=
  {s.install x (.closure k s.serial) with serial := s.serial+1}

theorem declared (s : State) (x : String) (k : Flavor) :
    lookup x (s.declare x k).env = some (.closure k s.serial) ∧
    (s.declare x k).serial = s.serial + 1 :=
  ⟨installed _ _ _,rfl⟩

end JsProof.Test262.Completions
