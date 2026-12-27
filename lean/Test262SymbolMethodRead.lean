import Test262SymbolMethodRun

/-! Read a finite sequence of bindings, primitive receiver calls and
assertions. The .call target must be a resolved pristine method or a
captured reference to that exact function. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 13000

namespace JsProof.Test262.SymbolMethod
abbrev lexAll := DataViewNumericScan.lexAll

namespace Parser
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (blockEnd close)
open SymbolPrototype (Member)

abbrev Arg := SymbolRegistryScript.Expr

structure Scope where
  vars : SymbolRegistryScript.Parser.Scope := {}
  captures : List (String × Member) := []

def Scope.method (s : Scope) (x : String) :=
  (s.captures.find? (fun e => e.1 == x)).map Prod.snd

def argument (env : Scope) (callback : Bool) : Reader Arg :=
  SymbolRegistryScript.Parser.primary env.vars callback
    (SymbolRegistryScript.Parser.expression env.vars callback 12)

def receiver (env : Scope) (callback : Bool) : Reader Arg
  | .word "Symbol" :: .dot :: .word "prototype" :: xs => some (.literal .other,xs)
  | .word "new" :: .word "Proxy" :: .lp :: .lc :: .rc :: .comma :: .lc :: .rc :: .rp :: xs =>
    some (.literal .other,xs)
  | xs => argument env callback xs

def member : Reader Member
  | .dot :: .word "toString" :: xs => some (.toString,xs)
  | .dot :: .word "valueOf" :: xs => some (.valueOf,xs)
  | .lb :: .word "Symbol" :: .dot :: .word "toPrimitive" :: .rb :: xs =>
    some (.toPrimitive,xs)
  | _ => none

def intrinsic : Reader Member
  | .word "Symbol" :: .dot :: .word "prototype" :: xs => member xs
  | .word "Object" :: .dot :: .word "getOwnPropertyDescriptor" :: .lp ::
    .word "Symbol" :: .dot :: .word "prototype" :: .comma :: .text t :: .rp ::
    .dot :: .word "get" :: xs =>
    if t = Assignments.ascii "description" then some (.description,xs) else none
  | _ => none

def reference (env : Scope) (ts : Tokens) : Option (Member × Tokens) := do
  if let some result := intrinsic ts then return result
  let .word idn :: xs := ts | none
  return (← env.method idn,xs)

def arguments (m : Member) : Tokens → Option Tokens
  | .rp :: xs => some xs
  | .comma :: xs => do
    guard (m = .toPrimitive)
    let (_,.rp :: tail) ← BigIntConversion.Parser.literal xs | none
    return tail
  | _ => none

def direct (x : Arg) : Reader Probe
  | .dot :: .word "description" :: xs => some (.operation (.inherited .description) x,xs)
  | .dot :: .word "hasOwnProperty" :: .lp :: .text t :: .rp :: xs =>
    if t = Assignments.ascii "description" then some (.operation .ownsDescription x,xs) else none
  | xs => do
    if let some (m,.lp :: rest) := member xs then
      if let .rp :: tail := rest then return (.operation (.inherited m) x,tail)
      guard (m = .toPrimitive)
      let (_,.rp :: tail) ← BigIntConversion.Parser.literal rest | none
      return (.operation (.inherited m) x,tail)
    return (.value x,xs)

def probe (env : Scope) (callback : Bool) : Reader Probe
  | .word "typeof" :: xs => do
    let (m,tail) ← reference env xs
    return (.value (.typeOf (.literal (.fn m.id))),tail)
  | .word "String" :: .lp :: xs => do
    let (x,.rp :: tail) ← argument env callback xs | none
    return (.operation .stringify x,tail)
  | .word "Symbol" :: .dot :: .word "prototype" :: .dot :: .word "description" :: xs =>
    some (.operation (.explicit .description) (.literal .other),xs)
  | ts => do
    if let some (m,.dot :: .word "call" :: .lp :: xs) := reference env ts then
      let (x,rest) ← receiver env callback xs
      return (.operation (.explicit m) x,← arguments m rest)
    if let some (m,.lp :: .rp :: rest) := reference env ts then
      return (.operation (.explicit m) (.literal .other),rest)
    let (x,xs) ← argument env callback ts
    direct x xs

def assertion (env : Scope) : Reader Statement
  | .word "throws" :: .lp :: .word "TypeError" :: .comma :: .word "function" ::
    .lp :: .rp :: .lc :: .word first :: xs => do
    let (x,tail) ← probe env true (.word first :: xs)
    return (.typeError x,← close none (← blockEnd tail))
  | .word name :: .lp :: .word "Object" :: .dot :: .word "getPrototypeOf" :: .lp :: xs => do
    let eq ← SymbolRealm.equality name
    let (x,.rp :: .comma :: .word "Symbol" :: .dot :: .word "prototype" :: rest) ←
      argument env false xs | none
    return (.prototype x eq,← close none rest)
  | .word name :: .lp :: xs => do
    let eq ← SymbolRealm.equality name
    let (x,.comma :: rest) ← probe env false xs | none
    let (y,tail) ← probe env false rest
    return (.compare x y eq,← close none tail)
  | _ => none

def bind (env : Scope) (kind name : String) (ts : Tokens) :
    Option (Scope × Statement × Tokens) := do
  guard (kind = "var" ∨ kind = "const")
  guard ((env.method name).isNone && (env.vars.bound name).isNone)
  if let some (m,.semi :: tail) := intrinsic ts then
    -- As in BigIntMethod, a Script var may introduce an own binding
    -- over the inherited Object.prototype.valueOf in a fresh realm.
    guard (Realm.scriptIdentifier name || (kind == "var" && name == "valueOf" && decide (m = .valueOf)))
    return ({env with captures := (name,m) :: env.captures},.bind name (.literal (.fn m.id)),tail)
  guard (env.vars.fresh name)
  let (x,.semi :: tail) ← argument env false ts | none
  let vars := {env.vars with locals := (name,false) :: env.vars.locals}
  return ({env with vars},.bind name x,tail)

def program : Nat → Scope → Tokens → Option Program
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,env,.word "assert" :: .dot :: xs => do
    let (stmt,tail) ← assertion env xs
    return stmt :: (← program n env tail)
  | n+1,env,.word kind :: .word name :: .gt :: xs => do
    let (next,stmt,tail) ← bind env kind name xs
    return stmt :: (← program n next tail)
  | _,_,_ => none

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  let xs := BigIntMethod.kinds false ts
  Parser.program xs.length {} xs

end JsProof.Test262.SymbolMethod
