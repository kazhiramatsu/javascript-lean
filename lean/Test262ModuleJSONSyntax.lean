import Test262ModuleJSONData

/-!
A closed import graph of source-text and synthetic JSON modules.
A module has a local environment and may read or publish values through
a fresh global property. Object paths contain only data-property reads.
Object identity, prototype identity and own-name counts are distinct.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleJSON
open Values

open Objects
open GeneratorMeta (V Store key num)
abbrev Tokens := Runtime.Tokens
abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

inductive Mode where
  | plain | property | asynchronous
  deriving Repr, DecidableEq

structure Use where
  fromModule : Modules.Request
  kind : Modules.ImportKind
  deriving Repr

def Use.item (u : Use) : Modules.Item := .request u.fromModule u.kind

structure Path where
  name : String
  keys : List Key
  deriving Repr

inductive Term where
  | data (d : Datum)
  | read (p : Path)
  | prototype (p : Path)
  | count (p : Path)
  | intrinsic (id : ObjectId)
  deriving Repr

structure Expected where
  value : Datum
  writable : Bool
  enumerable : Bool
  configurable : Bool
  deriving Repr

inductive Action where
  | same (x y : Term)
  | array (p : Path)
  | verify (p : Path) (k : Key) (expect : Expected)
  | write (name field : String) (d : Datum)
  | save (field name : String)
  deriving Repr

def Action.observation : Action → Bool
  | .same .. | .array .. | .verify .. => true
  | _ => false

structure Handler where
  target : String
  param : String
  body : Action
  deriving Repr

structure Program where
  file : String
  imports : List Use
  steps : List Action
  thenCall : Option Handler
  deriving Repr

def Program.record (p : Program) := Modules.record (p.imports.map Use.item)

namespace Read
def take : List Runtime.Lexeme → Tokens → Option Tokens
  | [],ts => some ts
  | _::_,[] => none
  | x::xs,t::ts => if x = t.lexeme then take xs ts else none

def localName (s : String) := ModuleLive.Parse.allowed s &&
  !["globalThis","Array","Object","verifyProperty","$DONE"].contains s

def boolean : Reader Bool
  | ⟨.word "true",_⟩::ts => some (true,ts)
  | ⟨.word "false",_⟩::ts => some (false,ts)
  | _ => none

def unsigned (neg : Bool) : Reader Datum
  | ⟨.number n,_⟩::ts =>
    let x := Number.ofNat n
    some (.number (if neg then x.negate else x),ts)
  | ⟨.tenths n scale,_⟩::ts => do
    let x ← Decimal.ofParts neg n (-Int.ofNat scale)
    return (.number x,ts)
  | _ => none

def literal : Reader Datum
  | ⟨.str s,_⟩::ts => some (.text s,ts)
  | ⟨.word "true",_⟩::ts => some (.flag true,ts)
  | ⟨.word "false",_⟩::ts => some (.flag false,ts)
  | ⟨.word "null",_⟩::ts => some (.null,ts)
  | ⟨.minus,_⟩::ts => unsigned true ts
  | ts => unsigned false ts

def more : Nat → Reader (List Key)
  | 0,_ => none
  | n+1,⟨.dot,_⟩::⟨.word k,_⟩::ts => do
    let (keys,t) ← more n ts
    return (key k :: keys,t)
  | n+1,⟨.lb,_⟩::⟨.number i,_⟩::⟨.rb,_⟩::ts => do
    let (keys,t) ← more n ts
    return (.string (NumberText.digits i) :: keys,t)
  | n+1,⟨.lb,_⟩::⟨.str s,_⟩::⟨.rb,_⟩::ts => do
    let (keys,t) ← more n ts
    return (.string s :: keys,t)
  | _+1,ts => some ([],ts)

def path : Reader Path
  | ⟨.word x,_⟩::ts => do
    guard (localName x || x == "globalThis")
    let (keys,t) ← more (ts.length+1) ts
    return (⟨x,keys⟩,t)
  | _ => none

def term (ts : Tokens) : Option (Term × Tokens) := do
  if let some (d,t) := literal ts then return (.data d,t)
  if let some t := take [.word "Array",.dot,.word "prototype"] ts then
    return (.intrinsic 1,t)
  if let some t := take [.word "Object",.dot,.word "prototype"] ts then
    return (.intrinsic 0,t)
  if let some t := take [.word "Object",.dot,.word "getPrototypeOf",.lp] ts then
    let (p,t) ← path t
    return (.prototype p,← take [.rp] t)
  if let some t := take [.word "Object",.dot,.word "getOwnPropertyNames",.lp] ts then
    let (p,t) ← path t
    return (.count p,← take [.rp,.dot,.word "length"] t)
  let (p,t) ← path ts
  return (.read p,t)

end Read

end JsProof.Test262.ModuleJSON
