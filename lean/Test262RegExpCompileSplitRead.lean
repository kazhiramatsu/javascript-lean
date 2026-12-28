import Test262RegExpCompileSplitRun

/-! Closed var initializers, one function body, one symbolic method call
and a nonempty list of SameValue observations. Both the captured
RegExp name and the optional limit argument must match their declarations.
The scanner rejects a line terminator after return. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.RegExpCompileSplit
abbrev lexAll := RegExpScan.lexAll

namespace Parser
open TypedArrayBrands (Tokens Reader)
open Values (Text Number)

def fresh (name : String) :=
  RegExpRecompile.Parser.legal name && !["Object","Symbol","Number","NaN","Infinity"].contains name

def compile (name : String) : Reader Text
  | .word k :: .dot :: .word "compile" :: .lp :: .text s :: .rp :: .semi :: ts => do
    guard (name = k)
    return (s,ts)
  | _ => none

def setupGetter (name : String) : Reader (Mode × Text)
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp :: .word k :: .comma ::
    .word "Symbol" :: .dot :: .word "match" :: .comma :: .lc :: ts => do
    guard (name = k)
    let .word "get" :: .colon :: .word "function" :: .lp :: .rp :: .lc :: xs := ts | none
    let (pat,.rc :: .rc :: .rp :: .semi :: rest) ← compile name xs | none
    return ((.getter,pat),rest)
  | _ => none

def amount : Reader Number
  | .decimal n :: xs => some (.ofNat n,xs)
  | .sign b :: .decimal n :: xs => some (if b then (Number.ofNat n).negate else .ofNat n,xs)
  | _ => none

def hook (name : String) : Reader (Mode × Text)
  | .word "var" :: .word k :: .gt :: .lc :: .word "valueOf" :: .colon ::
    .word "function" :: .lp :: .rp :: .lc :: ts => do
    guard (fresh k && decide (k ≠ name))
    let (pat,.word "return" :: xs) ← compile name ts | none
    let (n,.semi :: .rc :: .rc :: .semi :: rest) ← amount xs | none
    return ((.limit k n,pat),rest)
  | xs => setupGetter name xs

def tail : Mode → Tokens → Option Tokens
  | .getter,.rp :: .semi :: ts => some ts
  | .limit k _,.comma :: .word j :: .rp :: .semi :: ts => if k = j then some ts else none
  | _,_ => none

def result (name : String) (m : Mode) : Reader (String × Text)
  | .word "var" :: .word out :: .gt :: .word k :: .lb :: .word "Symbol" :: .dot ::
    .word "split" :: .rb :: .lp :: .text s :: ts => do
    guard (k = name ∧ fresh out = true ∧ out ≠ name)
    if let .limit j _ := m then guard (out ≠ j)
    return ((out,s),← tail m ts)
  | _ => none

def goals (out : String) : Nat → Tokens → Option (List (Objects.Key × Values.Datum))
  | _,[] => some []
  | n+1,xs => do
    let (.value k d,ts) ← RegExpItems.Parser.goal out xs | none
    return (k,d) :: (← goals out n ts)
  | 0,_ => none

def read : Tokens → Option Program
  | .word "var" :: .word name :: .gt :: .word rx :: .semi :: ts => do
    guard (fresh name)
    let p ← RegExpModifier.spelling rx
    guard (p.code.isEmpty)
    let ((m,pat),xs) ← hook name ts
    let ((out,s),ys) ← result name m xs
    guard (!ys.isEmpty)
    return ⟨name,p.pattern,m,pat,s,out,← goals out ys.length ys⟩
  | _ => none
end Parser

def parse (ts : Lex.Tokens) := Parser.read (ts.map Lex.Token.kind)
end JsProof.Test262.RegExpCompileSplit
