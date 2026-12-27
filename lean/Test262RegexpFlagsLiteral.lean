import Test262RegexpFlagsRun

/-! Receiver and literal syntax for RegExp.prototype.flags tests.
Only the current object binding may receive property assignments.
Each admitted getter has one effect on the declared log or throws
a new Test262Error. Literal bodies are independently validated. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 13500

namespace JsProof.Test262.RegexpFlags.Parser
open Objects
open RegExpFlags (Flag)
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (blockEnd)

structure Env where
  getter : Option String := none
  object : Option String := none
  log : Option String := none

def Env.safe (env : Env) (name : String) := Realm.scriptIdentifier name &&
  env.getter != some name && env.object != some name && env.log != some name

def snapshot : Tokens → Option Tokens
  | .word "Object" :: .dot :: .word "getOwnPropertyDescriptor" :: .lp ::
      .word "RegExp" :: .dot :: .word "prototype" :: .comma :: .text k :: .rp :: xs => do
    guard (k = Assignments.ascii "flags")
    return xs
  | _ => none

def flag (name : String) := RegExpFlags.order.find? fun f => f.spelling == name

theorem resolves (f : Flag) : flag f.spelling = some f := by cases f <;> rfl

def action (env : Env) : Reader Action
  | .word "throw" :: .word "new" :: .word "Test262Error" :: .lp :: .rp :: rest =>
    do return (.fail,← blockEnd rest)
  | .word name :: .word "+=" :: .text s :: rest => do
    guard (env.log = some name)
    return (.log s,← blockEnd rest)
  | _ => none

def fields (env : Env) (seen : List Flag) : Nat → Reader Entries
  | 0 => fun _ => none
  | n+1 => fun ts => do
    if let .rc :: rest := ts then return ([],rest)
    let .word "get" :: .word name :: .lp :: .rp :: .lc :: xs := ts | none
    let f ← flag name
    guard (!seen.contains f)
    let (a,tail) ← action env xs
    match tail with
    | .rc :: rest => return ([(f,a)],rest)
    | .comma :: more =>
      let (entries,rest) ← fields env (f :: seen) n more
      return ((f,a) :: entries,rest)
    | _ => none

def value (env : Env) : Reader Expr
  | .word "Symbol" :: .lp :: .rp :: xs => some (.symbol,xs)
  | .lb :: .rb :: xs => some (.array,xs)
  | .lc :: xs => do
    let (entries,rest) ← fields env [] 9 xs
    return (.ordinary entries,rest)
  | .word "RegExp" :: .dot :: .word "prototype" :: xs => some (.prototype,xs)
  | ts => do
    if let .word name :: rest := ts then
      if env.object == some name then return (.bound,rest)
    let (d,rest) ← BoxedMethod.Parser.literal ts
    return (.datum d,rest)

def borrowed (env : Env) : Reader Input
  | .word name :: .dot :: .word "call" :: .lp :: xs => do
    guard (env.getter = some name)
    let (v,.rp :: rest) ← value env xs | none
    return (.call v,rest)
  | _ => none

def direct : Reader Input
  | .word "new" :: .word "RegExp" :: .lp :: .text [] :: .comma :: .text flags ::
      .rp :: .dot :: .word "flags" :: rest => do
    guard (Pattern.empty flags).valid
    return (.direct (.empty flags),rest)
  | ts => do
    let (rx,.dot :: .word "flags" :: rest) ← StringFlags.Parser.token ts | none
    return (.direct (.literal rx),rest)

def input (env : Env) (ts : Tokens) : Option (Input × Tokens) :=
  borrowed env ts <|> direct ts

end JsProof.Test262.RegexpFlags.Parser
