import Test262StringSplitEvalObserve
import Test262RegExpInstanceStorageSyntax

/-! The nested language has a string literal receiver, the uncomputed
split property, and at most two arguments. No calls, assignments or
dynamic member accesses are admitted in the argument positions. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 4400000
namespace JsProof.Test262.StringSplitEval
open Objects
open Values (Text Number Datum)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State getter)
open PrimitiveHome (key)
open RegExpModifier (Source createRx entered Entered)
open RegExpMatch (Lookup resolve Resolved resolved)
open RegExpSymbolSplit (clone ops)
open RegExpTemplate (text)

def pattern (rev : List Char) : List Char → Option (Lex.Kind × Nat × List Char)
  | [] => none
  | '/' :: tail => do
    guard (!rev.isEmpty && !tail.head?.any idPart)
    let word := '/' :: rev.reverse ++ ['/']
    return (.word (String.ofList word),word.length,tail)
  | '\\' :: '/' :: tail => pattern ('/' :: '\\' :: rev) tail
  | '\\' :: _ => none
  | c :: cs => if 32 ≤ c.toNat ∧ c.toNat < 127 then pattern (c :: rev) cs else none

def atom (line : Bool) (c : Char) (cs : List Char) : Option (Lex.Kind × Nat × List Char) :=
  if c = '/' then pattern [] cs else RegExpInstanceStorage.atom line c cs

def scan (pos : Nat) (line : Bool) (rev : Lex.Tokens) : Nat → List Char → Option Lex.Tokens
  | _, [] => some rev.reverse
  | 0, _ => none
  | n+1, '/' :: '/' :: cs =>
    let (next,rest) := ArrayLines.comment (pos+2) cs
    scan next line rev n rest
  | n+1, '/' :: '*' :: cs => do
    let (width,inside,tail) ← ArrayBlocks.block cs
    scan (pos+2+width) (line || inside) rev n tail
  | n+1, c :: cs => do
    if whitespace c then
      return ← scan (pos+1) (line || c == '\n' || c == '\r') rev n cs
    guard (!(line && ArrayScan.restricted rev))
    let (kind,width,tail) ← atom line c cs
    scan (pos+width) false (⟨kind,pos,line⟩ :: rev) n tail

def lex (cs : List Char) : Option Tokens := do
  guard (!cs.contains '\n' && StringLiteralScan.compatible cs)
  let ts ← scan 0 false [] cs.length cs
  guard (RegExpArrowScan.permitted ts)
  return ts.map Lex.Token.kind

def rawPattern (s : String) : Option Text := do
  let '/' :: chars := bytes s | none
  let '/' :: rev := chars.reverse | none
  return rev.reverse.map Char.toNat

def value : Reader Datum
  | .word "undefined" :: rest => some (.undef,rest)
  | .word "NaN" :: rest => some (.number .nan,rest)
  | .word "null" :: rest => some (.null,rest)
  | .word "true" :: rest => some (.flag true,rest)
  | .word "false" :: rest => some (.flag false,rest)
  | .decimal n :: rest => do
    guard (n ≤ 9007199254740991)
    return (.number (.ofNat n),rest)
  | .sign true :: .decimal n :: rest => do
    guard (n ≤ 9007199254740991)
    return (.number (Number.ofNat n).negate,rest)
  | .text s :: rest => some (.text s,rest)
  | _ => none

def selector : Reader Selector
  | .word "ecmaSampleRe" :: rest => some (.named,rest)
  | .word spelling :: rest =>
    if let some raw := rawPattern spelling then some (.regexp raw,rest)
    else do
      let (d,tail) ← value (.word spelling :: rest)
      return (.plain d,tail)
  | ts => do
    let (d,tail) ← value ts
    return (.plain d,tail)

def arguments (s : Text) : Tokens → Option Call
  | [.rp] => some ⟨s,.plain .undef,.undef⟩
  | ts => do
    let (sep,rest) ← selector ts
    match rest with
    | [.rp] => some ⟨s,sep,.undef⟩
    | .comma :: tail =>
      let (lim,[.rp]) ← value tail | none
      return ⟨s,sep,lim⟩
    | _ => none

def syntaxOf : Tokens → Option Call
  | .text s :: .dot :: .word "split" :: .lp :: ts => arguments s ts
  | _ => none

end JsProof.Test262.StringSplitEval
