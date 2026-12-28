import Test262RegExpColumnsRun
import Test262RegExpControlRead

/-! All tables have distinct bindings for patterns, subjects, the
flag, the loop counter and the result. In later tables the same names
are assigned fresh values. No constructor, assert helper or inherited
global is implicitly used as a var. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.RegExpColumns
abbrev lexAll := RegExpGuardScan.lexAll

namespace Parser
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open RegExpControl.Parser (condition finish localName)
open Objects.RegExpEscape (readByte readWord)

structure Names where
  left : String
  right : String
  flag : String
  index : String
  result : String
  deriving DecidableEq

def start (declared : Bool) (ts : Tokens) : Option Tokens := do
  if declared then
    let .word "var" :: tail := ts | none
    return tail
  else return ts

def strings : Nat → Reader (List Text)
  | _,.text s :: .rb :: tail => some ([s],tail)
  | k+1,.text s :: .comma :: tail => do
    let (ss,rest) ← strings k tail
    return (s :: ss,rest)
  | _,_ => none

def column (declared : Bool) (ts : Tokens) : Option (String × List Text × Tokens) := do
  let .word x :: .gt :: .lb :: ts ← start declared ts | none
  let (ss,.semi :: rest) ← strings ts.length ts | none
  return (x,ss,rest)

def source : Text → Bool
  | [92,120,a,b] => (readByte a b).isSome
  | [92,117,a,b,c,d] => (readWord a b c d).isSome
  | _ => false

def subject : Text → Bool
  | [_] => true
  | _ => false

def header (first : Bool) (left right : String) : Reader (String × String)
  | .word "var" :: .word flag :: .gt :: .word "true" :: .semi :: .word "for" :: .lp :: ts => do
    guard (localName [left,right] flag)
    let .word idx :: .gt :: .decimal 0 :: .semi :: .word test :: .logical .coalesce ::
      .word name :: .dot :: .word "length" :: .semi :: .word inc :: .question :: .rp ::
      .lc :: rest ← start first ts | none
    guard (localName [left,right,flag] idx && test = idx && inc = idx && name = left)
    return ((flag,idx),rest)
  | _ => none

def invocation (left right flag idx : String) : Reader String
  | .word result :: .gt :: .lp :: .word "new" :: .word "RegExp" :: .lp ::
      .word pat :: .lb :: .word n :: .rb :: .rp :: .rp :: .dot :: .word "exec" :: .lp ::
      .word arg :: .lb :: .word m :: .rb :: .rp :: .semi :: ts => do
    guard (localName [left,right,flag,idx] result && pat = left && arg = right && n = idx && m = idx)
    let .word expected :: .lb :: .word k :: .rb :: rest ← condition result ts | none
    guard (expected = right ∧ k = idx)
    return (result,← finish flag rest)
  | _ => none

def table (first : Bool) (ts : Tokens) : Option (Names × Table × Tokens) := do
  let (a,xs,ts) ← column first ts
  let (b,ys,ts) ← column first ts
  guard (localName [] a && localName [a] b && xs.all source && ys.all subject &&
    xs.length = ys.length)
  let ((flag,idx),ts) ← header first a b ts
  let (answer,rest) ← invocation a b flag idx (← start first ts)
  return (⟨a,b,flag,idx,answer⟩,⟨xs,ys⟩,rest)

def more (current : Names) : Nat → Tokens → Option Program
  | _,[] => some []
  | k+1,ts => do
    let (names,t,rest) ← table false ts
    guard (current = names)
    return t :: (← more current k rest)
  | _,_ => none

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  guard (ts.all RegExpExecArguments.Parser.permitted)
  let (ns,t,rest) ← Parser.table true (ts.map Lex.Token.kind)
  return t :: (← Parser.more ns rest.length rest)

end JsProof.Test262.RegExpColumns
