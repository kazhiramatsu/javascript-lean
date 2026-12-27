import Test262StringGuardRun
import Test262StringRegExpScan

/-! A single intrinsic, optionally stored in a fresh binding. Consume
every assertion and require the same intrinsic at all use sites.
The only RegExp token is /./ in argument position. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.StringGuard
abbrev lexAll := StringRegExpScan.lexAll

namespace Parser
open TypedArrayBrands (Reader Tokens)
open BigIntMethod.Parser (blockEnd close)

def named : String → Option Method
  | "match" => some (.protocol .matching)
  | "matchAll" => some (.protocol .matchAll)
  | "replace" => some (.protocol .replace)
  | "replaceAll" => some (.protocol .replaceAll)
  | "search" => some (.protocol .search)
  | "split" => some (.protocol .split)
  | "normalize" => some .normalize
  | "localeCompare" => some .localeCompare
  | "toLowerCase" => some .lower
  | "toUpperCase" => some .upper
  | "toLocaleLowerCase" => some .localeLower
  | "toLocaleUpperCase" => some .localeUpper
  | _ => none

def direct : Reader Method
  | .word "String" :: .dot :: .word "prototype" :: .dot :: .word name :: xs =>
    do return (← named name,xs)
  | .word "String" :: .dot :: .word "prototype" :: .lb :: .word "Symbol" ::
      .dot :: .word "iterator" :: .rb :: xs => some (.iterator,xs)
  | _ => none

abbrev Alias := Option (String × Method)

def declaration : Reader Alias
  | .word "var" :: .word name :: .gt :: xs => do
    guard (Realm.scriptIdentifier name)
    let (m,.semi :: rest) ← direct xs | none
    return (some (name,m),rest)
  | xs => some (none,xs)

def reference (alias : Alias) : Reader Method := fun ts => do
  if let some (id,m) := alias then
    let .word used :: rest := ts | none
    guard (id = used)
    return (m,rest)
  direct ts

def kind (alias : Alias) : Reader (Option Method)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "typeof" :: xs => do
    let (m,.comma :: .text ty :: rest) ← reference alias xs | none
    guard (ty = Assignments.ascii "function")
    return (some m,← close none rest)
  | xs => some (none,xs)

def arg : Reader Arg
  | .word "/./" :: xs => some (.dot,xs)
  | xs => do
    let (d,rest) ← BoxedMethod.Parser.literal xs
    return (.literal d,rest)

def values : Nat → Reader (List Arg)
  | 0 => fun _ => none
  | fuel+1 => fun ts => do
    if let .rp :: rest := ts then return ([],rest)
    let (v,tail) ← arg ts
    match tail with
    | .rp :: xs => return ([v],xs)
    | .comma :: xs =>
      let (vs,rest) ← values fuel xs
      return (v :: vs,rest)
    | _ => none

def assertion (alias : Alias) : Reader (Method × List Arg)
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word "TypeError" :: .comma ::
      .word "function" :: .lp :: .rp :: .lc :: xs => do
    let (m,.dot :: .word "call" :: .lp :: ys) ← reference alias xs | none
    let (vs,rest) ← values ys.length ys
    return ((m,vs),← close none (← blockEnd rest))
  | _ => none

def more (alias : Alias) (m : Method) : Nat → Tokens → Option (List (List Arg))
  | _,[] => some []
  | 0,_ => none
  | fuel+1,ts => do
    let ((actual,vs),rest) ← assertion alias ts
    guard (actual = m)
    return vs :: (← more alias m fuel rest)

def script (ts : Tokens) : Option Program := do
  let (alias,ts) ← declaration ts
  let (seen,ts) ← kind alias ts
  let ((m,vs),ts) ← assertion alias ts
  guard (seen.getD m = m)
  return ⟨m,vs,← more alias m ts.length ts⟩

end Parser

def parse (ts : Lex.Tokens) := Parser.script (StringScripts.Parser.kinds false ts)

end JsProof.Test262.StringGuard
