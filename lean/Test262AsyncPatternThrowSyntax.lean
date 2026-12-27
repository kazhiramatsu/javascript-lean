import Test262AsyncBindingRead
import Test262AsyncParamsSelect

/-!
Positive synchronous Scripts that observe failure while instantiating
an async generator's lone destructured parameter. Class methods in this
fragment are extracted from the constructor or prototype before the
call. Extraction never constructs an instance.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Test262.AsyncPatternThrow
open Destructuring (Setup Test Pattern Site)

abbrev Tokens := Destructuring.Tokens
abbrev lexAll := Destructuring.lexAll
abbrev Check := String × Nat

inductive Form where
  | declaration
  | expression (name : Option String)
  | objectMethod
  | classMethod (expression isStatic : Bool)
  deriving Lean.ToExpr

def Form.model : Form → AsyncParams.Form
  | .declaration => ⟨true,.declaration⟩
  | .expression inner => ⟨true,.expression inner.isSome⟩
  | .objectMethod => ⟨true,.objectMethod "obj"⟩
  | .classMethod expr stat => ⟨true,.classMethod expr stat⟩

def Form.site : Form → Site
  | .objectMethod => .objectMethod true "obj" "method"
  | _ => .fn .generator

def Form.reserved : Form → List String
  | .objectMethod => ["obj"]
  | .classMethod .. => ["C","method"]
  | _ => ["f"]

structure Program where
  setup : List Setup
  form : Form
  pattern : Pattern
  names : List String
  argument : Destructuring.Expr
  expected : Runtime.Error
  again : Option String
  checks : List Check
  deriving Lean.ToExpr

def counter (item : Check) : Test :=
  .compare true (.read item.1) none (.const (.num item.2))

def Program.after (p : Program) : List Test :=
  match p.again with
  | some x => .advance x :: p.checks.map counter
  | none => p.checks.map counter

def Program.call (p : Program) : Destructuring.Program :=
  {setup := p.setup,site := p.form.site,pattern := p.pattern,names := p.names,
   argument := p.argument,expected := some p.expected,body := [],resume := false,
   after := p.after,reserved := p.form.reserved}

-- This object projection uses only prototype, method and length. The
-- arity of a single destructured parameter is zero with an outer
-- initializer and one otherwise, regardless of nested defaults.
def Program.signature (p : Program) : List AsyncParams.Param :=
  let init := match p.pattern with
    | .fallback .. => some (AsyncParams.Default.term .undef)
    | _ => none
  [⟨"",init⟩]

theorem selected (p : Program) :
    AsyncParams.select p.form.model p.signature = some (.object 4) :=
  AsyncParams.selected _ _

def Program.arity (p : Program) : Nat :=
  match p.pattern with
  | .fallback .. => 0
  | _ => 1

theorem length (p : Program) :
    AsyncParams.length p.form.model p.signature = some (AsyncParams.number p.arity) := by
  rw [AsyncParams.read_length,Program.signature,Program.arity]
  cases p.pattern <;> rfl

theorem no_construction (f : Form) (s : Destructuring.State) :
    (Destructuring.enter f.site).run s = some (.ok (),s) := by cases f <;> rfl

theorem generator (p : Program) : p.call.site.generator = true := by
  change p.form.site.generator = true
  cases p.form <;> rfl

end JsProof.Test262.AsyncPatternThrow
