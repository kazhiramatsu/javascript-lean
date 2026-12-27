import Test262SymbolRegistryExpr

/-! Read every call, hook and assertion from the token stream. The
scope maps each name to its mutability. The optional foreign Symbol
binding cannot be shadowed, reassigned or synthesized by a free name. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.SymbolRegistryScript.Parser
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (blockEnd close)

structure Scope where
  foreign : Option String := none
  locals : List (String × Bool) := []

def Scope.bound (s : Scope) (x : String) :=
  (s.locals.find? (fun entry => entry.1 == x)).map Prod.snd

def Scope.fresh (s : Scope) (x : String) :=
  Realm.scriptIdentifier x && s.foreign != some x && (s.bound x).isNone

def Scope.realm (s : Scope) (x : String) : Option BigIntMethod.Origin :=
  if x = "Symbol" then some .current else if s.foreign = some x then some .foreign else none

def object : Reader V
  | .lb :: .rb :: tail | .lc :: .rc :: tail => some (.other,tail)
  | .lc :: .word "toString" :: .colon :: .word "function" :: .lp :: .rp :: .lc :: xs => do
    match xs with
    | .word "return" :: .text t :: ys =>
      let .rc :: rest ← blockEnd ys | none
      return (.custom (.text t),rest)
    | _ =>
      let .rc :: rest ← BigIntConversion.Parser.failBody xs | none
      return (.custom .throwError,rest)
  | _ => none

def primary (env : Scope) (callback : Bool) (arg : Reader Expr) : Reader Expr
  | .word "Object" :: .lp :: xs => do
    let (x,.rp :: tail) ← arg xs | none
    return (.box x,tail)
  | .word "arguments" :: xs =>
    if callback then some (.literal .other,xs) else none
  | ts => do
    if let some (v,tail) := object ts then return (.literal v,tail)
    if let some (d,tail) := BigIntConversion.Parser.literal ts then return (.literal (.primitive d),tail)
    let .word name :: xs := ts | none
    if (env.bound name).isSome then return (.localVar name,xs)
    let r ← env.realm name
    let (member,tail) ← SymbolRealm.member xs
    if let .constant c := member then return (.literal (.token (.standard c)),tail)
    if let .lp :: ys := tail then
      let method := match member with | .method m => some m | _ => none
      if let .rp :: rest := ys then return (.invoke r method (.literal (.primitive .undef)),rest)
      let (x,.rp :: rest) ← arg ys | none
      return (.invoke r method x,rest)
    let .object id := member.value r | none
    return (.literal (.fn id),tail)

def term (env : Scope) (callback : Bool) (arg : Reader Expr) : Reader Expr
  | .word "typeof" :: xs => do
    let (x,tail) ← arg xs
    return (.typeOf x,tail)
  | xs => do
    let (x,tail) ← primary env callback arg xs
    if let .dot :: .word "description" :: rest := tail then return (.description x,rest)
    return (x,tail)

def expression (env : Scope) (callback : Bool) : Nat → Reader Expr
  | 0 => fun _ => none
  | n+1 => term env callback (expression env callback n)

def fault : String → Option Fault
  | "TypeError" => some .typeError
  | "Test262Error" => some .harness
  | _ => none

def assertion (env : Scope) : Reader Statement
  | .word "throws" :: .lp :: .word name :: .comma :: .word "function" ::
    .lp :: .rp :: .lc :: .word callee :: xs => do
    let e ← fault name
    let _ ← env.realm callee
    let (x,rest) ← expression env true 12 (.word callee :: xs)
    return (.catches e x,← close none (← blockEnd rest))
  | .word test :: .lp :: xs => do
    let eq ← SymbolRealm.equality test
    let (x,.comma :: tail) ← expression env false 12 xs | none
    let (y,rest) ← expression env false 12 tail
    return (.compare x y eq,← close none rest)
  | _ => none

def readProgram : Nat → Scope → Tokens → Option Program
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,env,.word "assert" :: .dot :: xs => do
    let (a,tail) ← assertion env xs
    return a :: (← readProgram n env tail)
  | n+1,env,.word kind :: .word name :: .gt :: xs => do
    guard ((kind = "var" ∨ kind = "const") ∧ env.fresh name)
    let (x,.semi :: tail) ← expression env false 12 xs | none
    let next := {env with locals := (name,kind == "var") :: env.locals}
    return .bind name x :: (← readProgram n next tail)
  | n+1,env,.word name :: .gt :: xs => do
    guard (env.bound name = some true)
    let (x,.semi :: tail) ← expression env false 12 xs | none
    return .bind name x :: (← readProgram n env tail)
  | _,_,_ => none

def read (shared : Bool) (ts : Lex.Tokens) : Option Program := do
  let xs := BigIntMethod.kinds false ts
  if shared then
    let (name,tail) ← SymbolRealm.setup xs
    readProgram tail.length {foreign := some name} tail
  else readProgram xs.length {} xs

end JsProof.Test262.SymbolRegistryScript.Parser
