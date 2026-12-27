import Test262StringPoisonRun

/-! Only declared counters and a single captured value cell can occur
in a getter. Property keys are fixed identifiers or explicitly resolved
well-known symbols. An initializer cannot read its own binding. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 13500

namespace JsProof.Test262.StringPoison.Parser
open Objects
open Values (Text)
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (blockEnd)

structure Env where
  objects : List String := []
  guardPair : Option (String × String) := none
  counter : Option String := none
  cell : Option String := none

def Env.available (env : Env) (name : String) :=
  Realm.scriptIdentifier name && !env.objects.contains name && env.counter != some name &&
    env.cell != some name && env.guardPair.all (fun p => p.1 != name && p.2 != name)

def errorBody : Tokens → Option Tokens
  | .word "throw" :: .word "new" :: .word "Test262Error" :: .lp :: .rp :: xs
  | .word "throw" :: .word "new" :: .word "Test262Error" :: xs => blockEnd xs
  | _ => none

def getter (env : Env) : Reader StringFlags.Getter := fun ts => do
  if let some rest := errorBody ts then return (.error,rest)
  let counter ← env.counter
  let .word "return" :: xs ← StringHook.Parser.tick counter ts | none
  if let .word name :: tail := xs then
    if env.cell == some name then return (.captured,← blockEnd tail)
  let (d,rest) ← BoxedMethod.Parser.literal xs
  return (.counted d,← blockEnd rest)

def symbol : Reader Key
  | .word "Symbol" :: .dot :: .word "match" :: xs => some (StringScripts.matchKey,xs)
  | .word "Symbol" :: .dot :: .word "replace" :: xs => some (StringFlags.replacementKey,xs)
  | _ => none

def key : Reader Key
  | .lb :: xs => do
    let (k,.rb :: tail) ← symbol xs | none
    return (k,tail)
  | .word "flags" :: xs => some (Strings.Protocol.flags,xs)
  | .word "toString" :: xs => some (Conversion.toStringKey,xs)
  | _ => none

def initializer : Reader Member
  | .word "Symbol" :: .lp :: .rp :: xs => some (.symbol,xs)
  | .lc :: .rc :: xs => some (.empty,xs)
  | xs => do
    let (d,rest) ← BoxedMethod.Parser.literal xs
    return (.datum d,rest)

def entry (env : Env) : Reader (Key × Member)
  | .word "get" :: xs => do
    let (k,.lp :: .rp :: .lc :: more) ← key xs | none
    let (body,tail) ← getter env more
    return ((k,.get body),tail)
  | ts => do
    let (k,tail) ← key ts
    match tail with
    | .colon :: xs =>
      let (v,rest) ← initializer xs
      return ((k,v),rest)
    | .lp :: .rp :: .lc :: .word "throw" :: .text why :: xs =>
      return ((k,.blocked false why),← blockEnd xs)
    | .lp :: .rp :: .lc :: xs => return ((k,.error),← errorBody xs)
    | _ => none

def entries (env : Env) (seen : List Key) : Nat → Reader Entries
  | 0 => fun _ => none
  | n+1 => fun ts => do
    if let .rc :: rest := ts then return ([],rest)
    let ((k,v),tail) ← entry env ts
    guard (!seen.contains k)
    match tail with
    | .rc :: xs => return ([(k,v)],xs)
    | .comma :: xs =>
      let (fields,rest) ← entries env (k :: seen) n xs
      return ((k,v) :: fields,rest)
    | _ => none

def source (env : Env) : Reader Literal
  | .lc :: xs => do
    let (fields,.semi :: rest) ← entries env [] 5 xs | none
    return (.ordinary fields,rest)
  | ts => do
    let (rx,.semi :: rest) ← StringFlags.Parser.token ts | none
    return (.regexp rx,rest)

def monitorBody (env : Env) (counter : String) : Reader (String × Text)
  | .word "var" :: .word name :: .gt :: .lc :: .word "toString" :: .lp :: .rp :: .lc :: xs => do
    guard (env.available name && name != counter && env.guardPair.isNone)
    let .word "throw" :: .text msg :: ys ← StringHook.Parser.tick counter xs | none
    let tail ← blockEnd ys
    match tail with
    | .comma :: .rc :: .semi :: rest | .rc :: .semi :: rest => return ((name,msg),rest)
    | _ => none
  | _ => none

end JsProof.Test262.StringPoison.Parser
