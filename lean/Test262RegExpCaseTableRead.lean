import Test262RegExpCaseTableRows

/-! Sealed tables of singleton primitive strings. Reject duplicate,
ambient and unbound names before reading a row binding. A
pattern variable holds one raw PatternCharacter in every row. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.RegExpCaseTable
open Objects
open Values (Text)
open Iteration
open Iteration.BindTriple (Triple ops layout)
open RegExpCaseProbe (Site)
open TypedArrayBrands (Tokens Reader)

abbrev lexAll := RegExpUnicodeScan.lexAll

inductive Column where
  | first | second | third
  deriving Lean.ToExpr, Repr

def Row.field (r : Row) : Column → Nat
  | .first => r.first
  | .second => r.second
  | .third => r.third

structure Names where
  a : String
  b : String
  c : String

def Names.lookup (n : Names) (s : String) : Option Column :=
  if s == n.a then some .first
  else if s == n.b then some .second
  else if s == n.c then some .third
  else none

structure Query where
  pattern : Column
  subject : Column
  flags : Text
  expected : Bool
  deriving Lean.ToExpr, Repr

structure Program where
  rows : List Row
  queries : List Query
  deriving Lean.ToExpr, Repr

def raw (n : Nat) := n < 0xA000 && RegExpCharacter.ordinary false n && n != 92

def entries : Tokens → Option (List Row × Tokens)
  | .rb :: .semi :: tail => some ([],tail)
  | .lb :: .text [a] :: .comma :: .text [b] :: .comma :: .text [c] :: .rb :: .comma :: tail => do
    guard (raw a && raw b && raw c)
    let (rs,rest) ← entries tail
    return (⟨a,b,c⟩ :: rs,rest)
  | .lb :: .text [a] :: .comma :: .text [b] :: .comma :: .text [c] ::
    .rb :: .rb :: .semi :: tail => do
    guard (raw a && raw b && raw c)
    return ([⟨a,b,c⟩],tail)
  | _ => none

def available (s : String) :=
  RegExpFoldEdge.inert s && s != "RegExp"

def head (table : String) : Reader Names
  | .word "for" :: .lp :: .word "var" :: .lb :: .word a :: .comma ::
    .word b :: .comma :: .word c :: .rb :: .word "of" :: .word name ::
    .rp :: .lc :: xs => do
    guard (name == table && available table && available a && available b && available c &&
      table != a && table != b && table != c && a != b && b != c && c != a)
    return (⟨a,b,c⟩,xs)
  | _ => none

def questions (n : Names) : Tokens → Option (List Query)
  | [.rc] => some []
  | .word "assert" :: .dot :: .word "sameValue" :: .lp ::
    .word "new" :: .word "RegExp" :: .lp :: .word p :: .comma :: .text f :: .rp ::
    .dot :: .word "test" :: .lp :: .word t :: .rp :: .comma :: .word b ::
    .rp :: .semi :: tail => do
    guard ((b == "true" || b == "false") && (RegExpCaseProbe.flags f).isSome)
    let q := Query.mk (← n.lookup p) (← n.lookup t) f (b == "true")
    return q :: (← questions n tail)
  | _ => none

def parse (ts : Lex.Tokens) : Option Program := do
  let .word "var" :: .word table :: .gt :: .lb :: xs := ts.map Lex.Token.kind | none
  let (rows,body) ← entries xs
  let (n,tests) ← head table body
  let qs ← questions n tests
  guard (!rows.isEmpty && rows.length ≤ 32 && !qs.isEmpty && qs.length ≤ 12)
  return ⟨rows,qs⟩

end JsProof.Test262.RegExpCaseTable
