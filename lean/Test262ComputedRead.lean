import Test262ComputedLex

/-!
Only literals, declared primitive locals and calls to a declared empty
function may be operands. A computed key has at most one operator.
Every caller checks the closing delimiter, so an additional operator
or an unparenthesized mix of coalescing and logical operators fails.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.WithComputed
open Values Objects

abbrev Read (A : Type) := Tokens → Option (A × Tokens)

def eat (k : Kind) : Tokens → Option Tokens
  | t :: ts => if k = t.kind then some ts else none
  | [] => none

def word : Read String
  | ⟨.word s,_⟩ :: rest => some (s,rest)
  | _ => none

def localIdent (ts : Tokens) : Option (String × Tokens) := do
  let (x,tail) ← word ts
  guard (Classes.localName x)
  return (x,tail)

def literal : Read Prim
  | ⟨.natural n,_⟩ :: rest => some (.natural n,rest)
  | ⟨.text s,_⟩ :: rest => some (.text s,rest)
  | ⟨.word "true",_⟩ :: rest => some (.flag true,rest)
  | ⟨.word "false",_⟩ :: rest => some (.flag false,rest)
  | ⟨.word "null",_⟩ :: rest => some (.null,rest)
  | ⟨.word "undefined",_⟩ :: rest => some (.undef,rest)
  | _ => none

def Global.canRead : Global → String → Bool
  | .localVar x _, y => x == y
  | _, _ => false

def Global.free : Global → String → Bool
  | .empty, _ => true
  | .cell x,y | .localVar x _, y | .emptyFunction x,y | .generator x _,y => !(x == y)

private def operand (g : Global) (ts : Tokens) : Option (Operand × Tokens) := do
  if let some (v,rest) := literal ts then return (.literal v,rest)
  let (s,rest) ← localIdent ts
  if let ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: more := rest then
    guard (g = .emptyFunction s)
    return (.call s,more)
  guard (g.canRead s)
  return (.variable s,rest)

def expression (g : Global) (ts : Tokens) : Option (Expression × Tokens) := do
  if let ⟨.functionKey src,_⟩ :: rest := ts then return (.functionKey src,rest)
  if let .generator name _ := g then
    if let ⟨.word x,_⟩ :: ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: rest := ts then
      guard (name = x)
      return (.iteratorKey x,rest)
  let (left,tail) ← operand g ts
  match tail with
  | ⟨.binary op,_⟩ :: more => do
    let (right,rest) ← operand g more
    return (.compute op left right,rest)
  | ⟨.logic op false,_⟩ :: more => do
    let (right,rest) ← operand g more
    return (.select op left right,rest)
  | ⟨.logic op true,_⟩ :: more => do
    let .variable x := left | none
    let (right,rest) ← operand g more
    return (.shortAssign op x right,rest)
  | ⟨.assign,_⟩ :: more => do
    let .variable x := left | none
    let (right,rest) ← operand g more
    return (.write x right,rest)
  | ⟨.update op,_⟩ :: more => do
    let .variable x := left | none
    let (right,rest) ← operand g more
    return (.update op x right,rest)
  | ⟨.question,_⟩ :: more => do
    let (yes,rest) ← operand g more
    let (no,after) ← operand g (← eat .colon rest)
    return (.choose left yes no,after)
  | _ => some (.atom left,tail)

/-- A newline after return would create a different function body.
    An arrow must be on the same line as its parameter-list end. -/
def returnBlock (ts : Tokens) : Option (Prim × Tokens) := do
  let expr ← eat (.word "return") (← eat .lc ts)
  let ⟨_,false⟩ :: _ := expr | none
  let (value,after) ← literal expr
  return (value, ← eat .rc (← eat .semi after))

def initializer : Read Initializer
  | ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: ⟨.arrow,false⟩ :: tail => do
    let (value,rest) ← returnBlock tail
    return (.arrow value,rest)
  | ts => do
    let (value,rest) ← literal ts
    return (.constant value,rest)

/-- Reserved words and escaped spellings are IdentifierName tokens
    in the property position only. They do not act as modifiers. -/
def propertyKey (g : Global) : Tokens → Option (Expression × Tokens)
  | ⟨.lb,_⟩ :: ts => do
    let (key,after) ← expression g ts
    return (key, ← eat .rb after)
  | ⟨.word name,_⟩ :: ts | ⟨.escaped name,_⟩ :: ts =>
    some (.atom (.literal (.text ((bytes name).map Char.toNat))),ts)
  | ⟨.text key,_⟩ :: ts => some (.atom (.literal (.text key)),ts)
  | ⟨.natural n,_⟩ :: ts => some (.atom (.literal (.natural n)),ts)
  | _ => none

theorem escaped_property (global : Global) (name : String) (line : Bool) (rest : Tokens) :
    propertyKey global (⟨.escaped name,line⟩ :: rest) =
      propertyKey global (⟨.word name,line⟩ :: rest) := rfl

theorem escaped_never_keyword (x y : String) (line : Bool) (rest : Tokens) :
    eat (.word x) (⟨.escaped y,line⟩ :: rest) = none := rfl

private def modifier (tag : String) (ts : Tokens) : Option Tokens := do
  let tail ← eat (.word tag) ts
  match tail with
  | ⟨.lp,_⟩ :: _ | ⟨.assign,_⟩ :: _ | ⟨.colon,_⟩ :: _ => none
  | _ => some tail

private def setterParam (ts : Tokens) : Option (String × Tokens) := do
  let (s,tail) ← word ts
  guard (Classes.localName s || s == "param")
  return (s,tail)

/-- A write closes over the unique uninitialized var preceding the class
    or object. The RHS has to name the setter parameter exactly. -/
def captureBlock (g : Global) (param : String) (ts : Tokens) : Option Tokens := do
  let .cell label := g | none
  guard (label ≠ param)
  let target ← eat (.word label) (← eat .lc ts)
  let tail ← eat (.word param) (← eat .assign target)
  eat .rc (← eat .semi tail)

def element (g : Global) (object : Bool) (ts : Tokens) : Option (Item × Tokens) := do
  let staticTail := if object then none else modifier "static" ts
  let head := staticTail.getD ts
  let (getter,setter,nameStart) := match modifier "get" head,modifier "set" head with
    | some rest,_ => (true,false,rest)
    | _,some rest => (false,true,rest)
    | _,_ => (false,false,head)
  let (key,tail) ← propertyKey g nameStart
  let delimiter := if object then Kind.colon else .assign
  if let some rhs := eat delimiter tail then
    guard (!getter && !setter)
    let (value,rest) ← initializer rhs
    let rest ← if object then some rest else eat .semi rest
    return (⟨staticTail.isSome,key,.field value⟩,rest)
  let params ← eat .lp tail
  let (kind,more) ← if setter then do
    let (param,rest) ← setterParam params
    pure (Method.setter param,rest)
  else pure (if getter then Method.getter else .ordinary,params)
  let body ← eat .rp more
  if let .setter param := kind then
    if let some rest := captureBlock g param body then
      return (⟨staticTail.isSome,key,.capture param⟩,rest)
  let (value,rest) ← returnBlock body
  return (⟨staticTail.isSome,key,.function kind value⟩,rest)

def elements (g : Global) (object : Bool) :
    Nat → Tokens → Option (List Item × Tokens)
  | 0, _ => none
  | n+1, ts => do
    let (first,tail) ← element g object ts
    if let some rest := eat .rc tail then return ([first],rest)
    let more ← if object then eat .comma tail else some tail
    let (next,rest) ← elements g object n more
    return (first :: next,rest)

end JsProof.Test262.Classes.WithComputed
