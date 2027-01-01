import ObjectModel

/- The source vocabulary for a closed strict ES module. Names are resolved in
   lexical frames. There is no fallback from an unknown name to a host action. -/
set_option backward.match.sparseCases false
namespace JsProof.Flow

abbrev Val := Objects.Value
abbrev Key := Objects.Key

/-- Identity shared with the Test262 well-known symbol table. -/
def hasInstanceKey : Key := .symbol 2

def big (x : Int) : Val := .primitive (.big x)
def flag (x : Bool) : Val := .primitive (.flag x)
def num (x : Nat) : Val := .primitive (.number (.ofNat x))
def text (xs : Values.Text) : Val := .primitive (.text xs)
def key (name : String) : Key := .string ((bytes name).map Char.toNat)

def keyValue : Key → Val
  | .string v => text v
  | .symbol id => .symbol id

/-- Ordinary Error and the six native errors with the same constructor
algorithm. AggregateError and SuppressedError have distinct signatures. -/
inductive ErrorKind where
  | base | eval | range | reference | syntaxError | typeError | uri
  deriving Repr, DecidableEq, Lean.ToExpr

namespace ErrorKind

def all : List ErrorKind := [.base,.eval,.range,.reference,.syntaxError,.typeError,.uri]

def label : ErrorKind → String
  | .base => "Error"
  | .eval => "EvalError"
  | .range => "RangeError"
  | .reference => "ReferenceError"
  | .syntaxError => "SyntaxError"
  | .typeError => "TypeError"
  | .uri => "URIError"

def offset : ErrorKind → Nat
  | .base => 0
  | .eval => 1
  | .range => 2
  | .reference => 3
  | .syntaxError => 4
  | .typeError => 5
  | .uri => 6

def named (name : String) := all.find? fun k => k.label == name

theorem recognized (k : ErrorKind) : named k.label = some k := by cases k <;> rfl

end ErrorKind

inductive Unary where
  | neg | not | voidOp
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Binary where
  | add | sub | mul | div | rem
  | eq | ne | lt | le | gt | ge
  | andOp | orOp | coalesce
  deriving Repr, DecidableEq, Lean.ToExpr

/-- Candidate direct calls on the standard Object binding. A lexical
binding with the same spelling takes priority at evaluation time. -/
inductive ObjectMethod where
  | define | defineMany | ownDescriptor | ownDescriptors
  | assign | create | isValue | hasOwn | getProto | setProto | extensible | preventExtensions
  deriving Repr, DecidableEq, Lean.ToExpr

def ObjectMethod.property : ObjectMethod → Key
  | .define => key "defineProperty"
  | .defineMany => key "defineProperties"
  | .ownDescriptor => key "getOwnPropertyDescriptor"
  | .ownDescriptors => key "getOwnPropertyDescriptors"
  | .assign => key "assign"
  | .create => key "create"
  | .isValue => key "is"
  | .hasOwn => key "hasOwn"
  | .getProto => key "getPrototypeOf"
  | .setProto => key "setPrototypeOf"
  | .extensible => key "isExtensible"
  | .preventExtensions => key "preventExtensions"

def ObjectMethod.parse (k : Key) : Option ObjectMethod :=
  [.define, .defineMany, .ownDescriptor, .ownDescriptors,
    .assign, .create, .isValue, .hasOwn, .getProto, .setProto, .extensible,
    .preventExtensions].find? fun tag => decide (tag.property = k)

inductive ProxyUse where
  | create | revocable | call
  deriving Repr, DecidableEq, Lean.ToExpr

inductive ReflectMethod where
  | read | write | has | remove | keys | own | define
  | getProto | setProto | extensible | preventExtensions
  deriving Repr, DecidableEq, Lean.ToExpr

def ReflectMethod.property : ReflectMethod → Key
  | .read => key "get"
  | .write => key "set"
  | .has => key "has"
  | .remove => key "deleteProperty"
  | .keys => key "ownKeys"
  | .own => key "getOwnPropertyDescriptor"
  | .define => key "defineProperty"
  | .getProto => key "getPrototypeOf"
  | .setProto => key "setPrototypeOf"
  | .extensible => key "isExtensible"
  | .preventExtensions => key "preventExtensions"

def ReflectMethod.parse (k : Key) : Option ReflectMethod :=
  [.read,.write,.has,.remove,.keys,.own,.define,.getProto,.setProto,.extensible,
    .preventExtensions].find? fun tag => decide (tag.property = k)

inductive MethodKind where
  | plain | getter | setter
  deriving Repr, DecidableEq, Lean.ToExpr

mutual
  inductive Expr where
    | lit (v : Val)
    | ident (name : String)
    | self
    | newTarget
    /-- The key expression is evaluated before consulting the home object's prototype. -/
    | superGet (property : Expr)
    | superCall (args : List Expr)
    /-- Private names are lexical and distinct from ordinary property keys.
    The declaration marker and static block occur only in class elements. -/
    | privateName (name : String)
    | privateGet (base : Expr) (name : String)
    | privateIn (name : String) (rhs : Expr)
    | hasKey (lhs rhs : Expr)
    | instanceOf (lhs rhs : Expr)
    | hasInstanceSymbol
    | staticBlock (body : List Stmt)
    /-- Constructor code is distinct from ordinary methods. The ordered
    elements carry staticness, a key expression and a method or initializer. -/
    | classDef (inner : Option String) (parent : Option Expr)
        (ctor : Option (List String × List Stmt)) (members : List (Bool × Expr × Expr))
        (display : Option Values.Text)
    | arrow (params : List String) (body : List Stmt) (name : Option Values.Text)
    /-- The inner binding of a named expression is independent of the
    inferred display name of an anonymous function. -/
    | function (binding : Option String) (params : List String) (body : List Stmt)
        (name : Option Values.Text)
    /-- A method definition is valid only as a literal field. -/
    | method (kind : MethodKind) (params : List String) (body : List Stmt)
    /-- A let loop creates its next binding just before evaluating update. -/
    | nextBinding (name : String) (update : Expr)
    | typeOf (arg : Expr)
    | delete (arg : Expr)
    | unary (op : Unary) (arg : Expr)
    | binary (op : Binary) (left right : Expr)
    | choose (test yes no : Expr)
    | get (base : Expr) (field : Key)
    | index (base field : Expr)
    | call (target : Expr) (args : List Expr)
    | construct (target : Expr) (args : List Expr)
    | objectCall (method : ObjectMethod) (args : List Expr)
    | isArrayCall (args : List Expr)
    | proxy (use : ProxyUse) (args : List Expr)
    | reflect (op : ReflectMethod) (args : List Expr)
    | reflectApply (args : List Expr)
    | reflectConstruct (args : List Expr)
    | array (items : List (Option Expr))
    | assign (target value : Expr)
    | modify (op : Binary) (target value : Expr)
    | update (increment returnOld : Bool) (target : Expr)
    /-- None denotes the literal prototype setter. Even a computed key
    that evaluates to "__proto__" still creates a data property. -/
    | record (fields : List (Option Expr × Expr))
    deriving Repr, Lean.ToExpr, Inhabited

  inductive Stmt where
    | skip
    | expr (value : Expr)
    /-- Internal operations for a lexical binding that can be reached
    before its declaration, including from nested functions. -/
    | reserve (writable : Bool) (name : String)
    | initLexical (name : String) (init : Expr)
    | declare (writable : Bool) (name : String) (init : Expr)
    | block (body : List Stmt)
    | branch (test : Expr) (yes no : Stmt)
    | loop (test : Expr) (body : Stmt)
    | forLoop (test update : Expr) (body : Stmt)
    | ret (value : Expr)
    | raise (value : Expr)
    | handle (body : Stmt) (binding : Option String) (handler : Stmt)
    | cleanup (body after : Stmt)
    | breakLoop
    | nextLoop
    deriving Repr, Lean.ToExpr, Inhabited
end

/-- Infer a name only for an anonymous definition, never for an
expression that happens to produce a function object. -/
def Expr.named (name : Option Values.Text) : Expr → Expr
  | .arrow params body _ => .arrow params body name
  | .function none params body _ => .function none params body name
  | .classDef none p c ms _ => .classDef none p c ms name
  | other => other

def Expr.namedLocal (name : String) (e : Expr) :=
  e.named (some ((bytes name).map Char.toNat))

def Expr.construction (callee : Expr) (args : List Expr) : Expr :=
  match callee with
  | .ident "Proxy" => .proxy .create args
  | _ => .construct callee args

def Expr.application (callee : Expr) (args : List Expr) : Expr :=
  match callee with
  | .get (.ident "Reflect") k =>
    if k = key "apply" then .reflectApply args
    else if k = key "construct" then .reflectConstruct args
    else match ReflectMethod.parse k with
      | some op => .reflect op args
      | none => .call callee args
  | .ident "Proxy" => .proxy .call args
  | .get (.ident "Proxy") k =>
    if k = key "revocable" then .proxy .revocable args else .call callee args
  | .get (.ident "Array") k =>
    if k = key "isArray" then .isArrayCall args else .call callee args
  | .get (.ident "Object") k =>
    match ObjectMethod.parse k with
    | some op => .objectCall op args
    | none => .call callee args
  | _ => .call callee args

structure Decl where
  name : String
  params : List String
  exported : Bool
  body : List Stmt
  deriving Repr, Lean.ToExpr, Inhabited

abbrev Module := List Decl

inductive Abrupt where
  | ret (value : Val)
  | throwValue (value : Val)
  | typeError
  | rangeError
  | referenceError
  | breakLoop
  | nextLoop
  deriving Repr, DecidableEq, Lean.ToExpr

abbrev Exit (A : Type) := Except Abrupt A

end JsProof.Flow
