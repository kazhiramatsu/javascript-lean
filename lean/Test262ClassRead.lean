import Test262ClassLex
import Test262ClassSyntax

/- Class declarations and anonymous class expressions, with default
   constructors and one lexical private environment per class. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes
open Values

abbrev Read (A : Type) := Tokens → Option (A × Tokens)

def eat (k : Kind) : Tokens → Option Tokens
  | t :: ts => if k = t.kind then some ts else none
  | [] => none

def word : Read String
  | ⟨.word name,_⟩ :: ts => some (name,ts)
  | _ => none

def className (s : String) : Bool :=
  match bytes s with
  | [c] => decide ('A' ≤ c ∧ c ≤ 'Z')
  | _ => false

def localName (s : String) : Bool :=
  match bytes s with
  | [c] => decide ('a' ≤ c ∧ c ≤ 'z')
  | _ => s == "obj" || s == "inst"

-- ASI can be used only at a boundary that cannot continue an expression.
-- In particular a newline before '(' or '.' is never a terminator.
def terminate (ts : Tokens) : Option Tokens :=
  match ts with
  | ⟨.semi,_⟩ :: rest => some rest
  | [] | ⟨.rc,_⟩ :: _ | ⟨.hidden _,true⟩ :: _ => some ts
  | ⟨.word w,true⟩ :: _ => if w == "in" || w == "instanceof" then none else some ts
  | _ => none

def literal : Read Datum
  | ⟨.text v,_⟩ :: ts => some (.text v,ts)
  | ⟨.natural n,_⟩ :: ts => some (.number (.ofNat n),ts)
  | ⟨.word "undefined",_⟩ :: ts => some (.undef,ts)
  | ⟨.word "null",_⟩ :: ts => some (.null,ts)
  | ⟨.word "true",_⟩ :: ts => some (.flag true,ts)
  | ⟨.word "false",_⟩ :: ts => some (.flag false,ts)
  | _ => none

private def atom (param : Option String) (ts : Tokens) : Option (Atom × Tokens) := do
  if let ⟨.word name,_⟩ :: rest := ts then
    if param = some name then return (.parameter,rest)
  let (value,rest) ← literal ts
  return (.literal value,rest)

private def access (param : Option String) (base : Base) (label : String) : Read Action
  | ⟨.assign,_⟩ :: ts => do
    let (a,rest) ← atom param ts
    return (.write base label a,rest)
  | ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: ts => some (.call base label (.literal .undef),ts)
  | ⟨.lp,_⟩ :: ts => do
    let (a,rest) ← atom param ts
    return (.call base label a,← eat .rp rest)
  | ts => some (.read base label,ts)

private def action (cell : Option String) (owner : String) (param : Option String) : Read Action
  | ⟨.word n,_⟩ :: ⟨.assign,_⟩ :: ts => do
    guard (cell == some n)
    let (a,rest) ← atom param ts
    return (.capture a,rest)
  | ⟨.word root,_⟩ :: ⟨.dot,_⟩ :: ⟨.hidden name,_⟩ :: ts => do
    guard (root == "this" || root == owner)
    access param (if root == "this" then .self else .owner) name ts
  | ⟨.word "this",_⟩ :: ⟨.dot,_⟩ :: ⟨.word name,_⟩ :: ts => do
    return (.publicCall name,← eat .rp (← eat .lp ts))
  | ts => do
    let (a,rest) ← atom param ts
    match rest with
    | ⟨.times,_⟩::⟨.natural k,_⟩::rest => return (.scale false a k,rest)
    | ⟨.divide,_⟩::⟨.natural k,_⟩::rest => return (.scale true a k,rest)
    | _ => return (.value a,rest)

private def errorMessage : Read Text
  | ⟨.rp,_⟩::ts => some ([],ts)
  | ⟨.text s,_⟩::ts => do return (s,← eat .rp ts)
  | _ => none

private def throwExpression (param : Option String) : Read Action
  | ⟨.word "new",_⟩::ts => do
    let (name,ts) ← word ts
    let (message,ts) ← errorMessage (← eat .lp ts)
    if name == "Test262Error" then return (.raiseHarness message,ts)
    guard (name == "TypeError")
    return (.raiseType,ts)
  | ts => do
    let (a,ts) ← atom param ts
    return (.raisePrimitive a,ts)

private def tailBody (cell : Option String) (owner : String) (param : Option String)
    (effect : Option Action) : Read Body
  | ⟨.rc,_⟩ :: ts => some ({effect},ts)
  | ⟨.word "throw",_⟩ :: ts => do
    guard (!ts.head?.any Token.line)
    let (result,rest) ← throwExpression param ts
    return (⟨effect,result⟩,← eat .rc (← terminate rest))
  | ⟨.word "return",_⟩ :: ts => do
    guard (!ts.head?.any Token.line)
    let (result,rest) ← action cell owner param ts
    return (⟨effect,result⟩,← eat .rc (← terminate rest))
  | _ => none

private def methodBody (cell : Option String) (owner : String) (param : Option String) (ts : Tokens) :
    Option (Body × Tokens) := do
  let ts ← eat .lc ts
  if let some out := tailBody cell owner param none ts then return out
  let (effect,rest) ← action cell owner param ts
  tailBody cell owner param (some effect) (← terminate rest)

private def parameter : Read (Option String)
  | ⟨.rp,_⟩ :: ts => some (none,ts)
  | ts => do
    let (name,rest) ← word ts
    guard (name == "value" || name == "val" || name == "v" || name == "param" || name == "_")
    return (some name,← eat .rp rest)

private def readMethod (cell : Option String) (owner name : String) (kind : MethodKind) (ts : Tokens) :
    Option (Member × Tokens) := do
  let (param,rest) ← parameter (← eat .lp ts)
  if kind = .getter then guard param.isNone
  if kind = .setter then guard param.isSome
  let (body,rest) ← methodBody cell owner param rest
  return (.method name kind body,rest)

private def allowedMember (name : String) (isStatic hidden : Bool) : Bool :=
  name != "constructor" && (hidden || (name != "prototype" && name != "hasOwnProperty")) &&
  -- The constructor's built-in own name/length would shadow an
  -- inherited static method with that spelling.
  (!isStatic || hidden || (name != "name" && name != "length"))

private def readMember (cell : Option String) (owner name : String) (isStatic hidden : Bool)
    (ts : Tokens) : Option (Member × Tokens) := do
  guard (allowedMember name isStatic hidden)
  if (eat .lp ts).isSome then
    return ← readMethod cell owner name (if hidden then .hidden else .ordinary) ts
  let (init,rest) ←
    match eat .assign ts with
    | none => some (Action.value (.literal .undef),ts)
    | some rest => action cell owner none rest
  -- Static initializers cannot observe a partially initialized binding.
  -- The public field fragment excludes built-in function property names.
  if isStatic then
    guard hidden
    let .value (.literal _) := init | none
  return (.field ⟨name,hidden,init⟩,← terminate rest)

private def segmentEffect (cell : Option String) (owner : String) (param : Option String)
    (ts : Tokens) : Option (Option Action × Tokens) := do
  match ts with
  | ⟨.rc,_⟩ :: _ | ⟨.word "yield",_⟩ :: _
  | ⟨.word "return",_⟩ :: _ | ⟨.word "throw",_⟩ :: _ => return (none,ts)
  | _ =>
    let (act,rest) ← action cell owner param ts
    return (some act,← terminate rest)

private def yieldValue (cell : Option String) (owner : String) (param : Option String)
    (ts : Tokens) : Option (Action × Tokens) := do
  match ts with
  | ⟨.semi,_⟩::_ | ⟨.rc,_⟩::_ => return (.value (.literal .undef),ts)
  | _ =>
    guard (!ts.head?.any Token.line)
    action cell owner param ts

private def segments (cell : Option String) (owner : String) (param : Option String)
    (rev : List Body) : Nat → Read GeneratorBody
  | 0, _ => none
  | n+1, ts => do
    let (effect,rest) ← segmentEffect cell owner param ts
    if let some tail := eat (.word "yield") rest then
      let (v,tail) ← yieldValue cell owner param tail
      return ← segments cell owner param (⟨effect,v⟩::rev) n (← terminate tail)
    let (finish,tail) ← tailBody cell owner param effect rest
    return (⟨rev.reverse,finish⟩,tail)

private def member (cell : Option String) (owner : String) (isStatic : Bool) : Read Member
  | ⟨.times,_⟩::⟨.word name,_⟩::ts => do
    guard (allowedMember name isStatic false)
    let (param,ts) ← parameter (← eat .lp ts)
    let (body,rest) ← segments cell owner param [] (ts.length+1) (← eat .lc ts)
    return (.generator name body,rest)
  | ⟨.word w,_⟩ :: ⟨.hidden name,_⟩ :: ts => do
    guard (name != "constructor" && (w == "get" || w == "set"))
    readMethod cell owner name (if w == "get" then .getter else .setter) ts
  | ⟨.hidden name,_⟩ :: ts => readMember cell owner name isStatic true ts
  | ⟨.word name,_⟩ :: ts => readMember cell owner name isStatic false ts
  | _ => none

private def elements (cell : Option String) (owner : String) (rev : List Element) : Nat → Read (List Element)
  | _, ⟨.rc,_⟩ :: ts => some (rev.reverse,ts)
  | 0, _ => none
  | fuel+1, ⟨.semi,_⟩ :: ts => elements cell owner rev fuel ts
  | fuel+1, ts => do
    let mark := eat (.word "static") ts
    let (m,rest) ← member cell owner mark.isSome (mark.getD ts)
    elements cell owner (⟨mark.isSome,m⟩::rev) fuel rest

private def start : Read (String × Bool)
  | ⟨.word "class",_⟩ :: ts => do
    let (name,rest) ← word ts
    return ((name,false),rest)
  | ⟨.word "var",_⟩ :: ts => do
    let (name,rest) ← word ts
    return ((name,true),← eat (.word "class") (← eat .assign rest))
  | _ => none

def declaration (cell : Option String) (prior : List ClassDecl) (ts : Tokens) : Option (ClassDecl × Tokens) := do
  let ((name,expression),rest) ← start ts
  guard (className name && !prior.any (fun c => c.name == name))
  let (parent,rest) ←
    match eat (.word "extends") rest with
    | none => some (none,rest)
    | some rest => do
      let (p,rest) ← word rest
      guard (prior.any fun c => c.name == p)
      pure (some p,rest)
  let (members,rest) ← elements cell name [] (rest.length+1) (← eat .lc rest)
  let cls : ClassDecl := ⟨name,parent,members⟩
  guard cls.checked
  let rest ← if expression then terminate rest else some rest
  return (cls,rest)

end JsProof.Test262.Classes
