import ObjectModel
import Test262NumberSurfaceConstants

/- The source vocabulary for a closed strict ES module. Names are resolved in
   lexical frames. There is no fallback from an unknown name to a host action. -/
set_option backward.match.sparseCases false
namespace JsProof.Flow

abbrev Val := Objects.Value
abbrev Key := Objects.Key

def big (x : Int) : Val := .primitive (.big x)
def flag (x : Bool) : Val := .primitive (.flag x)
def num (x : Nat) : Val := .primitive (.number (.ofNat x))
def text (xs : Values.Text) : Val := .primitive (.text xs)
def key (name : String) : Key := .string ((bytes name).map Char.toNat)

/-- Exactly the symbols whose implicit uses are represented in the
source realm. The JSCert bridge checks their Test262 names and identities. -/
inductive WellKnown where
  | hasInstance | toPrimitive | toStringTag
  deriving Repr, DecidableEq, Lean.ToExpr

def WellKnown.name : WellKnown → String
  | .hasInstance => "hasInstance"
  | .toPrimitive => "toPrimitive"
  | .toStringTag => "toStringTag"

def WellKnown.id : WellKnown → Nat
  | .hasInstance => 2
  | .toPrimitive => 11
  | .toStringTag => 0

def WellKnown.decode : Nat → Option WellKnown
  | 2 => some .hasInstance
  | 11 => some .toPrimitive
  | 0 => some .toStringTag
  | _ => none

theorem WellKnown.decoded (w : WellKnown) : decode w.id = some w := by
  cases w <;> rfl

def WellKnown.property (w : WellKnown) := key w.name

def WellKnown.read (k : Key) : Option WellKnown :=
  if k = property .hasInstance then some .hasInstance
  else if k = property .toPrimitive then some .toPrimitive
  else if k = property .toStringTag then some .toStringTag
  else none

def WellKnown.identity (w : WellKnown) : Key := .symbol w.id

def hasInstanceKey := WellKnown.hasInstance.identity
def primitiveKey := WellKnown.toPrimitive.identity
def tagKey := WellKnown.toStringTag.identity

theorem WellKnown.recognized (w : WellKnown) : read w.property = some w := by
  cases w <;> rfl

/-- Intrinsic numeric data properties. The Number surface also
checks the published SQRT1_2 property in the Math realm. -/
inductive NumericProperty where
  | checked (name : Test262.NumberSurface.Constant)
  | e | ln10 | ln2 | log10e | log2e | pi | sqrt2
  deriving Repr, Lean.ToExpr, DecidableEq

namespace NumericProperty

def base : NumericProperty → String
  | .checked .sqrtHalf => "Math"
  | .checked _ => "Number"
  | _ => "Math"

def label : NumericProperty → String
  | .checked c => c.name
  | .e => "E"
  | .ln10 => "LN10"
  | .ln2 => "LN2"
  | .log10e => "LOG10E"
  | .log2e => "LOG2E"
  | .pi => "PI"
  | .sqrt2 => "SQRT2"

def value : NumericProperty → Values.Number
  | .checked c => c.value
  | .e => Test262.Constants.Positive.e.value
  | .ln10 => Test262.Constants.Positive.ln10.value
  | .ln2 => Test262.Constants.Positive.ln2.value
  | .log10e => Test262.Constants.Positive.log10e.value
  | .log2e => Test262.Constants.Positive.log2e.value
  | .pi => Test262.Constants.Positive.pi.value
  | .sqrt2 => Test262.Constants.Positive.sqrt2.value

def numbers : List NumericProperty :=
  [.checked .maximum,.checked .minimum,.checked .nan,.checked .positive,.checked .negative,
    .checked .maxSafe,.checked .minSafe,.checked .epsilon]

def math : List NumericProperty := [.e,.ln10,.ln2,.log10e,.log2e,.pi,.checked .sqrtHalf,.sqrt2]

def select (props : List NumericProperty) (k : Key) : Option NumericProperty :=
  props.find? fun p => decide (key p.label = k)

end NumericProperty

/-- Non-writable global value properties. Local, captured and module
bindings take precedence. -/
def immutableGlobal : String → Option Val
  | "undefined" => some .undef
  | "NaN" => some (.primitive (.number .nan))
  | "Infinity" => some (.primitive (.number .posInfinity))
  | _ => none

/-- The immutable data descriptors exposed by the source reader. -/
inductive Fixed where
  | symbol (sym : WellKnown)
  | numeric (tag : NumericProperty)
  | objectPrototype
  | arrayPrototype
  deriving Repr, DecidableEq, Lean.ToExpr

def Fixed.base : Fixed → String
  | .symbol _ => "Symbol"
  | .numeric p => p.base
  | .objectPrototype => "Object"
  | .arrayPrototype => "Array"

def Fixed.property : Fixed → Key
  | .symbol w => w.property
  | .numeric p => key p.label
  | .objectPrototype | .arrayPrototype => key "prototype"

def Fixed.read (base : String) (k : Key) : Option Fixed :=
  match base with
  | "Symbol" => (WellKnown.read k).map .symbol
  | "Number" => (NumericProperty.select NumericProperty.numbers k).map .numeric
  | "Math" => (NumericProperty.select NumericProperty.math k).map .numeric
  | "Object" => if k = key "prototype" then some .objectPrototype else none
  | "Array" => if k = key "prototype" then some .arrayPrototype else none
  | _ => none

theorem Fixed.recognized (p : Fixed) : read p.base p.property = some p := by
  cases p with
  | symbol w => cases w <;> rfl
  | numeric p => cases p with
    | checked c => cases c <;> rfl
    | _ => rfl
  | _ => rfl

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
  | neg | pos | not | complement | voidOp
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Binary where
  | add | sub | mul | div | rem | exp
  | shl | shr | ushr | band | bxor | bor
  | eq | ne | lt | le | gt | ge
  | loose (invert : Bool)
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

/-- Direct conversion calls and the four non-coercing Number tests.
A local binding for the base name takes ordinary call semantics. -/
inductive ConversionCall where
  | number | bigint | string | boolean | isFinite | isNaN
  | finite | nan | integer | safe
  deriving Repr, DecidableEq, Lean.ToExpr

namespace ConversionCall

def base : ConversionCall → String
  | .number | .finite | .nan | .integer | .safe => "Number"
  | .bigint => "BigInt"
  | .string => "String"
  | .boolean => "Boolean"
  | .isFinite => "isFinite"
  | .isNaN => "isNaN"

def method : ConversionCall → Option Key
  | .finite => some (key "isFinite")
  | .nan => some (key "isNaN")
  | .integer => some (key "isInteger")
  | .safe => some (key "isSafeInteger")
  | _ => none

def direct : String → Option ConversionCall
  | "Number" => some .number
  | "BigInt" => some .bigint
  | "String" => some .string
  | "Boolean" => some .boolean
  | "isFinite" => some .isFinite
  | "isNaN" => some .isNaN
  | _ => none

def property (k : Key) : Option ConversionCall :=
  [.finite,.nan,.integer,.safe].find? fun c => decide (c.method = some k)

end ConversionCall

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
    | fixed (p : Fixed)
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
    | comma (left right : Expr)
    | choose (test yes no : Expr)
    | get (base : Expr) (field : Key)
    | index (base field : Expr)
    /-- Parentheses terminate the current optional chain. Its last
    operation can still supply a reference to a surrounding call or delete. -/
    | chain (base : Expr) (links : List ChainLink)
    | call (target : Expr) (args : List Expr)
    | construct (target : Expr) (args : List Expr)
    | objectCall (method : ObjectMethod) (args : List Expr)
    | isArrayCall (args : List Expr)
    | conversionCall (use : ConversionCall) (args : List Expr)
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

  inductive ChainLink where
    | get (optional : Bool) (name : Key)
    | index (optional : Bool) (field : Expr)
    | privateGet (optional : Bool) (name : String)
    | call (optional : Bool) (args : List Expr)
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

def ChainLink.guarded : ChainLink → Bool
  | .get b _ | .index b _ | .privateGet b _ | .call b _ => b

/-- Deleting a private field is a syntax error even when the base
would short-circuit. An outer public property is a separate target. -/
def Expr.privateTarget : Expr → Bool
  | .privateGet .. => true
  | .chain _ links => match links.getLast? with
    | some (.privateGet ..) => true
    | _ => false
  | _ => false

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

/-- Only a string literal can supply a computed intrinsic name here.
The fallback retains the original reference for every ordinary call. -/
def Expr.application (callee : Expr) (args : List Expr) : Expr :=
  let target : Expr := match callee with
    | .index (.ident name) (.lit (.primitive (.text xs))) => .get (.ident name) (.string xs)
    | _ => callee
  match target with
  | .get (.ident "Reflect") k =>
    if k = key "apply" then .reflectApply args
    else if k = key "construct" then .reflectConstruct args
    else match ReflectMethod.parse k with
      | some op => .reflect op args
      | none => .call callee args
  | .ident "Proxy" => .proxy .call args
  | .ident name =>
    match ConversionCall.direct name with
    | some op => .conversionCall op args
    | none => .call callee args
  | .get (.ident "Number") k =>
    match ConversionCall.property k with
    | some op => .conversionCall op args
    | none => .call callee args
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
  | syntaxError
  | breakLoop
  | nextLoop
  deriving Repr, DecidableEq, Lean.ToExpr

abbrev Exit (A : Type) := Except Abrupt A

end JsProof.Flow
