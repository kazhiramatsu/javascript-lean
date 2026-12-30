import Test262RegExpExecFallbackAssert
import Test262RegExpArrowScan

/-! Read the literal array, non-callable assignment and the normal
and throwing borrowed calls. The shorthand object really binds exec.
Only the closed array elements supported by the evaluator are read. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.RegExpExecFallback
open Objects
open Values (Text Datum)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpTemplate (text Frame Created create created library)
open RegExpCallableResult (initial iteratorPath matchPath)
open RegExpExec (execKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open Iteration
abbrev lexAll := RegExpArrowScan.lexAll

namespace Parser

def pattern (spelling : String) : Option Nat := do
  let ['/',c,'/'] := bytes spelling | none
  guard ('a' ≤ c ∧ c ≤ 'z' ∨ 'A' ≤ c ∧ c ≤ 'Z')
  return c.toNat

def atom : Reader Atom
  | .word "null" :: xs => some (.primitive .null,xs)
  | .word "undefined" :: xs => some (.primitive .undef,xs)
  | .word "true" :: xs => some (.primitive (.flag true),xs)
  | .word "false" :: xs => some (.primitive (.flag false),xs)
  | .text s :: xs => some (.primitive (.text s),xs)
  | .decimal n :: xs => do
    guard (n ≤ 9007199254740991)
    return (.primitive (.number (.ofNat n)),xs)
  | .word "Symbol" :: .dot :: .word "iterator" :: xs => some (.iterator,xs)
  | .lc :: .rc :: xs => some (.ordinary,xs)
  | .lb :: .rb :: xs => some (.array,xs)
  | .word rx :: xs => do return (.regexp (← pattern rx),xs)
  | _ => none

def atoms : Nat → Reader (List Atom)
  | n+1,ts => do
    let (value,tail) ← atom ts
    match tail with
    | .rb :: .rp :: .lc :: xs => return ([value],xs)
    | .comma :: xs =>
      let (rest,more) ← atoms n xs
      return (value :: rest,more)
    | _ => none
  | _,_ => none

def borrowed : Reader Unit
  | .word "RegExp" :: .dot :: .word "prototype" :: .lb :: .word "Symbol" ::
    .dot :: .word "match" :: .rb :: .dot :: .word "call" :: .lp :: ts => some ((),ts)
  | _ => none

def kind : String → Option Expected
  | "TypeError" => some .typeError
  | "RangeError" => some .rangeError
  | _ => none

def throws : Reader Expected
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word name :: .comma ::
    .lp :: .rp :: .word "=>" :: xs => do return (← kind name,xs)
  | _ => none

def header : Reader (List Atom)
  | .word "for" :: .lp :: .word "var" :: .word "exec" :: .word "of" :: .lb :: xs => atoms 12 xs
  | _ => none

def assignment : Reader (String × Nat)
  | .word "var" :: .word name :: .gt :: .word rx :: .semi :: .word ref :: .dot ::
    .word "exec" :: .gt :: .word "exec" :: .semi :: xs => do
    guard (name = ref ∧ RegExpStrictReset.safe ["exec","RangeError","Symbol"] name = true)
    return ((name,← pattern rx),xs)
  | _ => none

def first (name : String) : Reader Text
  | .word ref :: .comma :: .text s :: .rp :: .semi :: xs => do
    guard (name = ref)
    return (s,xs)
  | _ => none

def object : Tokens → Option Text
  | [.lc,.word "exec",.rc,.comma,.text s,.rp,.rp,.semi,.rc] => some s
  | _ => none

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  guard (RegExpArrowScan.permitted ts)
  let (values,tail) ← Parser.header (ts.map Lex.Token.kind)
  let ((name,c),tail) ← Parser.assignment tail
  let (_,tail) ← Parser.borrowed tail
  let (s,tail) ← Parser.first name tail
  let (kind,tail) ← Parser.throws tail
  let (_,tail) ← Parser.borrowed tail
  return ⟨values,c,s,← Parser.object tail,kind⟩

end JsProof.Test262.RegExpExecFallback
