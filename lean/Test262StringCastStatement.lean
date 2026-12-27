import Test262StringCastInput

/-! The method and all three operands are resolved without looking at
the result assertions. The borrow form allows a non-string receiver.
A direct call requires a literal string. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000

namespace JsProof.Test262.StringCast.Parser
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (blockEnd close)
open Values (Text)

def header : Tokens → Option Tokens
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "typeof" ::
      .word "String" :: .dot :: .word "prototype" :: .dot :: .word "replaceAll" ::
      .comma :: .text label :: xs => do
    guard (label = Assignments.ascii "function")
    close none xs
  | xs => some xs

def call (env : Scope) (name : String) (self : Atom) (ts : Tokens) :
    Option (Application × Tokens) := do
  let mode ← StringReplace.method name
  let (q,.comma :: xs) ← atom env ts | none
  let (r,.rp :: tail) ← atom env xs | none
  return (⟨mode,self,q,r⟩,tail)

def application (env : Scope) : Reader Application
  | .text _ :: .dot :: .word name :: .dot :: .word "call" :: .lp :: xs
  | .word "String" :: .dot :: .word "prototype" :: .dot :: .word name :: .dot ::
      .word "call" :: .lp :: xs => do
    let (self,.comma :: more) ← atom env xs | none
    call env name self more
  | .text s :: .dot :: .word name :: .lp :: xs => call env name (.datum (.text s)) xs
  | _ => none

def returning (env : Scope) (result : String) (ts : Tokens) : Option (Statement × Tokens) := do
  let (a,.semi :: .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word id ::
    .comma :: .text text :: xs) ← application env ts | none
  guard (result = id)
  return (.run a (.text result text),← close none xs)

def exception : String → Option Goal
  | "TypeError" => some .typeError
  | "Test262Error" => some .error
  | _ => none

def assertion (env : Scope) : Reader Statement
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word err :: .comma ::
      .word "function" :: .lp :: .rp :: .lc :: xs => do
    let (a,tail) ← application env xs
    return (.run a (← exception err),← close none (← blockEnd tail))
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word id :: .comma ::
      .decimal n :: xs => do
    guard (env.counters.contains id && decide (n ≤ 9007199254740991))
    return (.count id n,← close none xs)
  | _ => none

def assign (env : Scope) (id : String) : Reader (Scope × Statement)
  | .decimal 0 :: .semi :: xs =>
    some (({env with counters := id :: env.counters},.zero id),xs)
  | ts => do
    guard (env.value id)
    let (statement,xs) ← returning env id ts <|> (do
      let (v,more) ← initializer env ts
      return (.assign id v,more))
    return ((env,statement),xs)

def step (env : Scope) : Reader (Scope × Statement)
  | .word "var" :: .word id :: ts => do
    guard (Realm.scriptIdentifier id && !env.bound.contains id)
    let next := {env with bound := id :: env.bound}
    match ts with
    | .semi :: xs => return ((next,.assign id (.datum .undef)),xs)
    | .gt :: xs => assign next id xs
    | _ => none
  | .word id :: .gt :: ts => do
    guard (env.bound.contains id)
    assign env id ts
  | ts => do
    let (a,xs) ← assertion env ts
    return ((env,a),xs)

end JsProof.Test262.StringCast.Parser
