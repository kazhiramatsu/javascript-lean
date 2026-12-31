import Test262FunctionNameAssignmentSplice

/-! Hole tokens are private to this grammar. No token from the ordinary lexer can supply one. Each spine segment must lex independently, excluding interpolation inside a string or a single identifier. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionNameAssignment
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme Input)
open FunctionAnonymousBinding (scanBody)
open FunctionNameFor (Sample Form Checked checked title Created created)

abbrev piece := FunctionNameFor.piece
abbrev scheme := FunctionNameFor.scheme
abbrev plain := FunctionNameFor.plain
abbrev lexAll := FunctionNameFor.lexAll

theorem lexed {s ts} (spelling : plain s = true) (ok : SmScanner.lex scheme s = .ok ts) :
    lexAll s = .ok ts := FunctionNameFor.lexed spelling ok

theorem plain_join {a b} (ha : plain a = true) (hb : plain b = true) :
    plain (a ++ b) = true := by
  unfold plain FunctionNameFor.plain at *
  rw [SmScanner.bytes_append,List.all_append,ha,hb]
  rfl

theorem plain_before {a : SmScanner.Piece} {b} (ha : plain a.text = true)
    (hb : plain b = true) : plain (a.before b) = true := by
  apply plain_join ha
  unfold SmScanner.Piece.gap
  split
  · exact plain_join (a:="\n") rfl hb
  · exact hb


def slot : Lexeme := .word "#insertion"

def scanPiece (s : Text) :=
  Numeral.Scanner.Stream.scan piece (s.length+1) false (s.map Char.ofNat)

def appendSegments : List Text → Option Tokens
  | [] => some []
  | t::ts => do return ⟨slot,false⟩ :: ((← scanPiece t) ++ (← appendSegments ts))

def front (p : Pieces) : Option Tokens := do
  return (← scanPiece p.head) ++ (← appendSegments (p.more.take 4))

def back (p : Pieces) := appendSegments (p.more.drop 4)

def scanParts (p : Pieces) : Option Tokens := do
  guard (separated p.head p.more)
  return (← front p) ++ (← back p)

def template (text : Text) : Option Tokens := do
  guard (text.length ≤ 2048)
  scanParts (← parts text)

theorem expanded {text ts} (ok : template text = some ts) (code : Text) :
    ∃ p, scanParts p = some ts ∧ Spliced text code (p.expand code) := by
  obtain ⟨_,_,next⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨p,hit,done⟩ := Assign.bind_some_iff.mp next
  exact ⟨p,done,spliced hit code⟩

def direct (ts : Tokens) : Option (Text × Tokens) := do
  let (s,t) ← FunctionNameFor.tagged (← take [.word "eval",.lp] ts)
  return (s,← take [.rp,.semi] t)

end JsProof.Test262.FunctionNameAssignment
