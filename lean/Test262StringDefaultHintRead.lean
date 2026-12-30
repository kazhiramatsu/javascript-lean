import Test262StringDefaultHintSyntax
import Test262RegExpArrowScan

/-! The tree permits cuts at physical LF boundaries. A declaration
body follows its header on the next nontrivial line. The assignment
of a method may omit its semicolon immediately before the boundary. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000

namespace JsProof.Test262.StringDefaultHint
open Objects
open StringScripts (World State getter proto)
open PrimitiveHome (key)
open Values (Datum Text Number)
open TypedArrayBrands (Tokens Reader)

def property : Lex.Kind → Option Text
  | .text s => some s
  | .word s => do guard (identifier s); return Assignments.ascii s
  | _ => none

def fields : Reader Fields
  | .rc :: rest => some ([],rest)
  | key :: .colon :: .decimal n :: rest => do
    let s ← property key
    guard (s ≠ Assignments.ascii "__proto__" ∧ n ≤ 9007199254740991)
    match rest with
    | .rc :: tail => return ([(s,n)],tail)
    | .comma :: tail =>
      let (xs,tail) ← fields tail
      return ((s,n)::xs,tail)
    | _ => none
  | _ => none

def declaration (x : String) : Tokens → Option Command
  | [.word "new",.word "String",.lp,.rp,.semi] => some (.construct x none)
  | [.word "new",.word "String",.lp,.text s,.rp,.semi] => some (.construct x (some s))
  | .lc :: ts => do
    let (fs,[.semi]) ← fields ts | none
    return .data x fs
  | _ => none

def expression : Reader Query
  | .word x :: .equal false false :: .text s :: .comma :: ts => some (.loose x s,ts)
  | .word x :: .sign false :: .text s :: .comma :: ts => some (.add x (.text s),ts)
  | .word x :: .sign false :: .word y :: .comma :: ts => some (.add x (.name y),ts)
  | .word o :: .lb :: .word x :: .rb :: .comma :: ts => some (.field o x,ts)
  | .word x :: .word "in" :: .lc :: ts => do
    let (fs,.comma :: tail) ← fields ts | none
    return (.member x fs,tail)
  | _ => none

def expected : Tokens → Option Datum
  | [.word "true",.rp,.semi] => some (.flag true)
  | [.word "false",.rp,.semi] => some (.flag false)
  | [.text s,.rp,.semi] => some (.text s)
  | [.decimal n,.rp,.semi] => do
    guard (n ≤ 9007199254740991)
    return .number (Number.ofNat n)
  | _ => none

def hook : String → Option Hook
  | "valueOf" => some .valueOf
  | "toString" => some .toString
  | _ => none

def statement : Tokens → Option Item
  | [] => some .trivia
  | [.word "function",.word fn,.lp,.rp] => do
    guard (Realm.scriptIdentifier fn)
    return .function fn
  | [.lc] => some .opening
  | [.rc] => some .closing
  | [.word fn,.lp,.rp,.semi] => some (.apply fn)
  | .word "var" :: .word x :: .gt :: ts => do
    guard (Realm.scriptIdentifier x)
    return .instruction (← declaration x ts)
  | .word x :: .dot :: .word name :: .gt :: .word "function" ::
      .lp :: .rp :: .lc :: .word "return" :: .text s :: .semi :: .rc :: rest => do
    match rest with
    | [] | [.semi] => return .instruction (.install x (← hook name) s)
    | _ => none
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: ts => do
    let (q,rest) ← expression ts
    return .instruction (.assert q (← expected rest))
  | _ => none

def line (s : String) : Option Item := do
  guard (!(bytes s).contains '\n')
  let ts ← RegExpArrowScan.initial s.utf8ByteSize s
  guard (RegExpArrowScan.permitted ts)
  statement (ts.map Lex.Token.kind)

def chunks (s : String) : Option (Array (String × Item)) := do
  let mut out := #[]
  for row in s.splitOn "\n" do
    out := out.push (row,← line row)
  return out

end JsProof.Test262.StringDefaultHint
