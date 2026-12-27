import Test262ProtoRealmSyntax

/-!
Read only complete argument lists. The foreign generator constructor
path checks the decoded eval text against a closed generator expression.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ProtoRealm
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Read
open JsProof.Test262.Runtime (Lexeme)
abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

def take : List Lexeme → Tokens → Option Tokens
  | [],ts => some ts
  | _,[] => none
  | k::ks,t::ts => if k = t.lexeme then take ks ts else none

def word : Reader String
  | ⟨.word x,_⟩::ts => some (x,ts)
  | _ => none

def name (ts : Tokens) : Option (String × Tokens) := do
  let (x,t) ← word ts
  guard (Realm.scriptIdentifier x && (Intrinsic.global x).isNone)
  return (x,t)

def target (ts : Tokens) : Option (String × Tokens) := do
  let (x,t) ← word ts
  if (Intrinsic.global x).isSome then return (x,t)
  name ts

def declaration : Reader Bool
  | ⟨.word "var",_⟩::ts => some (false,ts)
  | ⟨.word "let",_⟩::ts => some (true,ts)
  | _ => none

def supplied : Reader Input
  | ⟨.word "null",_⟩::ts => some (.literal .null,ts)
  | ⟨.word "undefined",_⟩::ts => some (.literal .undef,ts)
  | ⟨.word "true",_⟩::ts => some (.literal (.flag true),ts)
  | ⟨.word "false",_⟩::ts => some (.literal (.flag false),ts)
  | ⟨.word "NaN",_⟩::ts => some (.literal .nan,ts)
  | ⟨.word "Infinity",_⟩::ts => some (.literal (.infinity false),ts)
  | ⟨.minus,_⟩::⟨.word "Infinity",_⟩::ts => some (.literal (.infinity true),ts)
  | ⟨.number n,_⟩::ts => some (.literal (.number false n),ts)
  | ⟨.minus,_⟩::⟨.number n,_⟩::ts => some (.literal (.number true n),ts)
  | ⟨.str s,_⟩::ts => some (.literal (.text s),ts)
  | ⟨.lc,_⟩::⟨.rc,_⟩::ts => some (.object,ts)
  | ts => do return (.symbol,← take [.word "Symbol",.lp,.rp] ts)

def args : Reader Argument
  | ⟨.rb,_⟩::ts => some (.empty,ts)
  | ⟨.number n,_⟩::⟨.rb,_⟩::ts => some (.length n,ts)
  | ⟨.number a,_⟩::⟨.comma,_⟩::⟨.number b,_⟩::⟨.rb,_⟩::ts => some (.yearMonth a b,ts)
  | ⟨.str a,_⟩::⟨.comma,_⟩::⟨.str b,_⟩::⟨.rb,_⟩::ts => some (.strings a b,ts)
  | ⟨.lb,_⟩::⟨.rb,_⟩::⟨.rb,_⟩::ts => some (.emptyArray,ts)
  | ⟨.lc,_⟩::⟨.rc,_⟩::⟨.rb,_⟩::ts => some (.emptyObject,ts)
  | ts => do
    if let some tail := take [.word "function",.lp,.rp,.lc,.rc,.rb] ts then
      return (.executor,tail)
    let (x,t) ← name ts
    if let some tail := take [.rb] t then return (.callback x,tail)
    return (.view x,← take [.comma,.number 0,.rb] t)

def operation (ts : Tokens) : Option ((Operation × String) × Tokens) := do
  if let some t := take [.word "Reflect",.dot,.word "construct",.lp] ts then
    let (x,t) ← target t
    let (a,t) ← args (← take [.comma,.lb] t)
    let (c,t) ← name (← take [.comma] t)
    return ((.reflect x a,c),← take [.rp,.semi] t)
  let t ← take [.word "Array",.dot] ts
  let (method,t) ← word t
  let (c,t) ← name (← take [.dot,.word "call",.lp] t)
  if method = "from" then
    return ((.fromEmpty,c),← take [.comma,.lb,.rb,.rp,.semi] t)
  guard (method == "of")
  let ⟨.number x,_⟩::⟨.comma,_⟩::⟨.number y,_⟩::⟨.comma,_⟩::⟨.number z,_⟩::t ←
    take [.comma] t | none
  return ((.ofThree x y z,c),← take [.rp,.semi] t)

def expected (ts : Tokens) : Option (Expected × Tokens) := do
  let (x,t) ← target ts
  if let some tail := take [.dot,.word "prototype"] t then return (.selected x,tail)
  let (y,t) ← word (← take [.dot] t)
  guard (Intrinsic.global y).isSome
  return (.intrinsic (.globalOf x) y,← take [.dot,.word "prototype"] t)

def comparison (dest : Destination) (x : String) (ts : Tokens) :
    Option (Command × Tokens) := do
  let ((op,c),t) ← operation ts
  let t ← take [.word "assert",.dot,.word "sameValue",.lp,.word "Object",.dot,
    .word "getPrototypeOf",.lp] t
  let (result,t) ← name t
  let (expect,t) ← expected (← take [.rp,.comma] t)
  let tail := match t with
    | ⟨.comma,_⟩::⟨.str _,_⟩::rest => rest
    | rest => rest
  return (.compare dest x op c result expect,← take [.rp,.semi] tail)

end Read
end JsProof.Test262.ProtoRealm
