import Test262RegExpCompileAliasRun

/-! Closed expressions consist of already-declared names, literal
regexps and normal compile calls. The operand of an indirect read
must be a binding, never a guessed intrinsic or an implicit global. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.RegExpCompileAlias.Parser
open Values (Text)
open TypedArrayBrands (Reader Tokens)
open RegExpRecompile.Parser (legal literal flags query)
open BigIntMethod.Parser (close)

def parameter (names : List String) : Reader Input
  | .word "undefined" :: rest => some (.direct .absent,rest)
  | .text s :: rest => some (.direct (.text s),rest)
  | .word k :: rest => do
    if names.contains k then return (.variableRef k,rest)
    return (.direct (.literal (← literal k)),rest)
  | _ => none

def arguments (names : List String) : Reader (Input × Option Text)
  | .rp :: rest => some ((.direct .absent,none),rest)
  | ts => do
    let (p,xs) ← parameter names ts
    let (f,tail) ← flags xs
    return ((p,f),tail)

def expression (names : List String) : Reader Expression
  | .word k :: .dot :: .word "compile" :: .lp :: xs => do
    guard (names.contains k)
    let ((p,f),rest) ← arguments names xs
    return (.call k p f,rest)
  | .word k :: rest => do
    if names.contains k then return (.ref k,rest)
    return (.literal (← literal k),rest)
  | _ => none

def identical (names : List String) (ts : Tokens) : Option (Statement × Tokens) := do
  let (expr,.comma :: .word target :: more) ← expression names ts | none
  guard (names.contains target)
  return (.same expr target,← close none more)

def assertion (names : List String) : Reader Statement
  | .word k :: .dot :: .word "compile" :: xs =>
    identical names (.word k :: .dot :: .word "compile" :: xs)
  | .word k :: .dot :: xs => do
    guard (names.contains k)
    let (a,tail) ← query xs
    return (.action k a,tail)
  | ts => identical names ts

def statement (names : List String) : Reader Statement
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: ts => assertion names ts
  | .word k :: .dot :: .word "lastIndex" :: .gt :: .decimal n :: .semi :: tail => do
    guard (names.contains k && decide (n ≤ 2^53))
    return (.action k (.position n),tail)
  | .word k :: .gt :: ts => do
    guard (names.contains k)
    let (x,.semi :: tail) ← expression names ts | none
    return (.assign k x,tail)
  | ts => do
    let (x,.semi :: tail) ← expression names ts | none
    return (.evaluate x,tail)

end JsProof.Test262.RegExpCompileAlias.Parser
