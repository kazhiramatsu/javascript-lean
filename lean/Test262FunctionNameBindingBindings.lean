import Test262FunctionNameFor
import Test262BindingPattern

/-! NamedEvaluation of defaults at a binding property, a binding
element or a plain parameter. The destructuring runtime supplies
undefined, not the identity of the default. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionNameBinding
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme Input)
open FunctionAnonymousBinding (scanBody)
open FunctionNameFor (Sample Form Pair Checked checked title Created created)

inductive Site where
  | field | element | parameter
  deriving Repr, DecidableEq, Lean.ToExpr

def Site.name : Site → String
  | .field => "prop1"
  | .element => "elem1"
  | .parameter => "param1"

def kind (f : Form) : Destructuring.FunctionKind :=
  match f.flavor.kind with
  | .regular => .ordinary
  | .generator => .generator
  | .classValue => .classValue
  | .arrow => .arrow

def init (f : Form) : Destructuring.Expr :=
  .literal (kind f) (match f.label with | some x => .explicit x | none => .inferred)

def pattern (k : Site) (f : Form) : Destructuring.Pattern :=
  let item := Destructuring.Pattern.fallback (.bind k.name) (init f)
  match k with
  | .field => .object [.property (.key (.name k.name)) item]
  | .element => .array [item]
  | .parameter => item

def start (k : Site) (parameter : Bool) : Destructuring.State :=
  {locals := [(k.name,if parameter then none else some .undef)],
    heap := [(0,if k == .element then .array [] else .object [])],nextId := 1}

def subject : Site → Destructuring.Value
  | .field | .element => .obj 0
  | .parameter => .undef

def runBinding (k : Site) (f : Form) : Destructuring.Action Destructuring.Value := do
  Destructuring.bindValue (pattern k f) (subject k)
  let v ← Destructuring.readName k.name
  Destructuring.property v (.name "name")

def tag (k : Site) (f : Form) := title f (FunctionMetadata.ascii k.name)

def Bound (k : Site) (parameter : Bool) (f : Form) :=
  Created f (FunctionMetadata.ascii k.name) ∧ ∃ t,
    (runBinding k f).run (start k parameter) = some (.ok (.str (tag k f)),t) ∧
    Destructuring.lookup k.name t.locals = some (some (.obj 1)) ∧
    Destructuring.lookup 1 t.heap = some (.callable (kind f) (.str (tag k f)))

end JsProof.Test262.FunctionNameBinding
