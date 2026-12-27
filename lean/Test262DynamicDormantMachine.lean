import Test262DynamicDormantRead

/-!
Projected Script semantics. Global declaration instantiation handles functions before var redeclarations. A repeated var requires the function to be present and cannot replace the value. A declaration contributes an empty completion, preserving the preceding directive through UpdateEmpty. Expression evaluation may replace the completion. The external import evaluator is arbitrary, including failure.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicDormant
inductive Name where
  | smoosh | f | fn
  deriving DecidableEq, Repr

inductive Place where
  | global (id : Name)
  | lexical (id : Name)
  | expression
  deriving Repr

def Form.place : Form → Place
  | .arrowExpr | .arrowBlock => .lexical .f
  | .asyncArrowExpr | .asyncArrowBlock => .expression
  | .functionBody | .functionReturn => .global .fn
  | _ => .global .f

structure Closure where
  strict : Bool
  code : Option (Form × DynamicSyntax.Expr)
  deriving Repr

inductive Result where
  | directive
  | function (id : Nat)
  | promise (id : Nat)
  deriving Repr, DecidableEq

structure Env where
  functions : List Closure := []
  globals : List (Name × Nat) := []
  lexical : List (Name × Nat) := []
  completion : Option Result := none
  entered : List DynamicSyntax.Expr := []
  deriving Repr

def initial (strict : Bool) : Env :=
  {completion := if strict then some .directive else none}

def Env.create (s : Env) (place : Place) (body : Closure) : Env :=
  let id := s.functions.length
  let t := {s with functions := s.functions ++ [body]}
  match place with
  | .global name => {t with globals := (name,id) :: s.globals}
  | .lexical name => {t with lexical := (name,id) :: s.lexical}
  | .expression => {t with completion := some (.function id)}

inductive Command where
  | instantiate (place : Place) (body : Closure)
  | repeatedVar (name : Name)
  | evaluate (expr : DynamicSyntax.Expr)
  deriving Repr

abbrev Host (σ : Type) := DynamicSyntax.Expr → σ → Option (Nat × σ)

def step {σ} (host : Host σ) (s : Env) (state : σ) : Command → Option (Env × σ)
  | .instantiate place body => some (s.create place body,state)
  | .repeatedVar name => do
    guard (s.globals.any (fun x => decide (x.1 = name)))
    return (s,state)
  | .evaluate expr => do
    let (id,t) ← host expr state
    return ({s with completion := some (.promise id),entered := s.entered ++ [expr]},t)

def execute {σ} (host : Host σ) (s : Env) (state : σ) : List Command → Option (Env × σ)
  | [] => some (s,state)
  | op :: more => do
    let (t,next) ← step host s state op
    execute host t next more

def prelude (strict duplicate : Bool) : List Command :=
  if duplicate then
    [.instantiate (.global .smoosh) ⟨strict,none⟩,.repeatedVar .smoosh]
  else []

def Program.closure (p : Program) (strict : Bool) : Closure :=
  ⟨strict,some (p.form,p.body)⟩

def Program.code (p : Program) (strict : Bool) : List Command :=
  prelude strict p.duplicate ++ [.instantiate p.form.place (p.closure strict)]

def Program.eval {σ} (p : Program) (strict : Bool) (host : Host σ) (state : σ) :=
  execute host (initial strict) state (p.code strict)

end JsProof.Test262.DynamicDormant
