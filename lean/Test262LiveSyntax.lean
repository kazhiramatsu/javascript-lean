import Test262ModuleLink
import Test262Assert

/-!
Positive synchronous Source Text Module graphs. The existing linker
selects (owner, local name) pairs. Binding locations remain distinct even
when two modules use identical source names and initial values.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ModuleLive
open Values

abbrev Location := Modules.Binding
abbrev Request := Modules.Request

inductive Body where
  | basic (result : Datum)
  | update (x : String) (value result : Datum)
  deriving Repr, DecidableEq

inductive Callable where
  | ordinary (body : Body)
  | generator (result : Datum)
  | classDecl (valueOf staticName : Option Datum)
  deriving Repr, DecidableEq

-- Every definition in a module is evaluated at most once. The owning
-- module and the declared name identify one creation site.
inductive V where
  | scalar (d : Datum)
  | callable (site : Location) (display : String) (kind : Callable)
  | space (owner : String)
  -- Shared by all modules evaluated in one realm. The core reader has
  -- no literal for this identity. A host operation must provide it.
  | globalObject
  deriving Repr, DecidableEq

def V.same : V → V → Bool
  | .scalar a,.scalar b => Harness.same a b
  | .callable x _ _,.callable y _ _ => decide (x = y)
  | .space x,.space y => decide (x = y)
  | .globalObject,.globalObject => true
  | _,_ => false

def string (s : String) : V := .scalar (.text ((bytes s).map Char.toNat))
def undef : V := .scalar .undef

def V.typeName : V → String
  | .scalar .undef => "undefined"
  | .scalar (.number _) => "number"
  | .scalar (.big _) => "bigint"
  | .scalar (.flag _) => "boolean"
  | .scalar (.text _) => "string"
  | .callable .. => "function"
  | _ => "object"

inductive Call where
  | apply | generatorNext | constructValue | staticName
  deriving Repr, DecidableEq

inductive Expr where
  | literal (d : Datum)
  | name (x : String)
  | typeOf (x : String)
  | property (x key : String)
  | nested (x first second : String)
  | has (key x : String)
  | call (x : String) (how : Call)
  deriving Repr, DecidableEq

inductive Operation where
  | read (rhs : Expr)
  | assign (x : String) (value : Datum)
  deriving Repr, DecidableEq

-- The default export of a declaration and the default export of a
-- parenthesized function expression have different initialization times.
inductive Declaration where
  | variable (rhs : Option Expr)
  | lexical (immutable : Bool) (rhs : Expr)
  | definition (display : String) (kind : Callable) (hoisted : Bool)
  deriving Repr, DecidableEq

-- §8.2.3 and §16.2.1.7.3.1. The internal name of a default
-- expression is inaccessible to source assignments. It is not const.
def Declaration.defaultExpr (rhs : Expr) : Declaration := .lexical false rhs

inductive Cmd where
  | declaration (x : String) (decl : Declaration)
  | request (r : Request) (kind : Modules.ImportKind)
  | publish (x external : String)
  | forward (external : String) (r : Request) (key : String)
  | star (r : Request)
  | assign (x : String) (rhs : Expr)
  | increment (x : String)
  | observe (equal : Bool) (left right : Expr)
  | throws (error : Runtime.Error) (op : Operation)
  | empty
  deriving Repr, DecidableEq

abbrev Code := List Cmd

-- A private resolution key for the namespace target of "export * as".
-- Source import/export names in this fragment are IdentifierNames. The
-- key is also hidden from dynamic namespace membership and reads.
def namespaceKey := "*namespace*"

def sourceOf (x : String) : Code → Option (Request × String)
  | [] => none
  | .request r (.named key localName) :: rest =>
    if localName = x then some (r,key) else sourceOf x rest
  | .request r (.namespaceObject localName) :: rest =>
    if localName = x then some (r,namespaceKey) else sourceOf x rest
  | _::rest => sourceOf x rest

-- ParseModule in the current draft forwards imported namespaces too.
-- In ES2025, the namespace case still used a local export entry.
def project (code : Code) : Cmd → Modules.Item
  | .declaration x _ => .declaration x .unsupported
  | .request _ (.namespaceObject x) => .declaration x .unsupported
  | .request r kind => .request r kind
  | .publish x y =>
    match sourceOf x code with
    | none => .publish y x
    | some (r,key) => .forward y r key
  | .forward y r key => .forward y r key
  | .star r => .star r
  | _ => .effect .unsupported

def record (code : Code) : Modules.Record :=
  -- Forwarding a local import must not create another evaluation
  -- dependency at the position of its export list.
  let base := Modules.record (code.map (project code))
  let requests := code.filterMap fun cmd => match cmd with
    | .request r _ | .star r | .forward _ r _ => some r
    | _ => none
  { base with
    requests
    exports := ⟨namespaceKey,.own namespaceKey⟩ :: base.exports
    locals := namespaceKey :: base.locals }

structure UnitSource where
  name : String
  code : Code
  deriving Repr

abbrev Graph := List UnitSource

def database (graph : Graph) : Modules.Table :=
  graph.map fun src => (src.name,.valid (record src.code))

def resolve (db : Modules.Table) (owner key : String) : Option Modules.Resolution :=
  Modules.resolve db ((Modules.loadBudget db + 1)^2) (.query [] ⟨owner,key⟩)

end JsProof.Test262.ModuleLive
