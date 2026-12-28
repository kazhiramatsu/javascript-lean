import Test262BlockBindingsScope

/-!
Compile simple formal parameters and var declarations into an activation before evaluating any statement. A block consumes its lexically scoped declarations, while outgoing var declarations remain available for hoisting. Source identifiers exclude f, the sole nested function name.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BlockBindings
open Values (Text)
open GeneratorMeta (V key ascii num str unpack repack)
open EvalLexical (Binding select)
open LexicalInit (install access)
open AnnexProperty (allowed permit)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)

def literal (v : Literal) := Expr.atom (.literal v)
def noneCmd := Cmd.step .skip

def sequence (a b : Cmd) : Cmd :=
  match a,b with
  | .step .skip,b => b
  | a,.step .skip => a
  | a,b => .seq a b

structure Plan where
  locals : List Binder := []
  vars : List String := []
  code : Cmd := noneCmd
  probes : Nat := 0
  closures : Nat := 0
  localFn : Bool := false
  leaves : Bool := false
  deriving Lean.ToExpr

def Plan.append (a b : Plan) : Plan :=
  { locals := a.locals ++ b.locals
    vars := a.vars ++ b.vars
    code := sequence a.code b.code
    probes := a.probes+b.probes
    closures := a.closures+b.closures
    localFn := a.localFn || b.localFn
    leaves := a.leaves || b.leaves }

def distinct : List String → Bool
  | [] => true
  | x :: xs => !xs.contains x && distinct xs

def Plan.valid (p : Plan) (args : List String) :=
  distinct (args ++ p.vars ++ p.locals.map Binder.name) && decide (p.closures ≤ 1)

def Plan.block (p : Plan) : Plan :=
  let code := if p.localFn then Cmd.seq (.step .allocate) p.code else p.code
  {p with code := .scope p.locals code,locals := [],localFn := false}

def Plan.wrap (p : Plan) : Option Plan := do
  guard (p.valid [])
  pure p.block

def initParameters : List String → List Literal → Cmd
  | [],_ => noneCmd
  | x :: xs,[] => sequence (.step (.init x (literal .undef))) (initParameters xs [])
  | x :: xs,v :: vs => sequence (.step (.init x (literal v))) (initParameters xs vs)

def activate (params : List String) (args : List Literal) (vars : List String) (body : Cmd) : Cmd :=
  let ds := (params++vars).map (fun x => Binder.mk x false)
  .scope ds (sequence (initParameters params args) (sequence (initParameters vars []) body))

structure Program where
  function : Option String
  params : List String
  args : List Literal
  code : Plan
  expected : Option Literal
  deriving Lean.ToExpr

def Program.varNames (p : Program) (strict : Bool) :=
  if !strict && p.code.closures == 1 then "f" :: p.code.vars else p.code.vars

def Program.compile (p : Program) (strict : Bool) :=
  match p.function with
  | none => p.code.code
  | some _ => activate p.params p.args (p.varNames strict) p.code.block.code

def Program.count (p : Program) := p.code.probes + if p.expected.isSome then 1 else 0

theorem both_routes {p : Program} (closure : p.code.closures = 1) :
    p.varNames true = p.code.vars ∧ p.varNames false = "f" :: p.code.vars := by
  rw [Program.varNames,Program.varNames,closure]
  exact ⟨rfl,rfl⟩

theorem same_route {p : Program} (plain : p.code.closures = 0) :
    p.compile true = p.compile false := by
  cases h : p.function <;> simp only [Program.compile,h,Program.varNames,plain] <;> rfl

theorem hoisted (params names : List String) (args : List Literal) (body : Cmd) :
    activate params args names body =
    .scope ((params++names).map (fun x => Binder.mk x false))
      (sequence (initParameters params args) (sequence (initParameters names []) body)) := rfl

end JsProof.Test262.BlockBindings
