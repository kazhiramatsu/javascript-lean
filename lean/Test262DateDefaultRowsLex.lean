import Test262StringLiteralScan

/-! Only cuts at a line terminator are legal. Continuations carry the
cumulative byte offset. Combining each successive prefix applies the
same restricted-line check even with empty or comment-only pieces. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.DateDefaultRows

def stitch (a b c d : Option Lex.Tokens) : Result Lex.Tokens := do
  let first ← StringLiteralScan.combine a b
  let next ← StringLiteralScan.combine (some first) c
  StringLiteralScan.combine (some next) d

def lexFour (a b c d s : String) : Result Lex.Tokens :=
  if s = (a ++ b) ++ (c ++ d) then
    stitch (StringLiteralScan.first a) (StringLiteralScan.second a b)
      (StringLiteralScan.continuation (a.utf8ByteSize+b.utf8ByteSize) c.utf8ByteSize c)
      (StringLiteralScan.continuation
        (a.utf8ByteSize+b.utf8ByteSize+c.utf8ByteSize) d.utf8ByteSize d)
  else reject "syntax" "Date source pieces do not reassemble"

def chunks (s : String) :=
  let (left,right) := ArrayScan.chunks s
  (ArrayScan.chunks left,ArrayScan.chunks right)

def lexAll (s : String) : Result Lex.Tokens :=
  let ((a,b),(c,d)) := chunks s
  lexFour a b c d s

theorem lexed {a b c d s : String} {x y z w ts} {i j k n : Nat}
    (pieces : s = (a ++ b) ++ (c ++ d))
    (asize : a.utf8ByteSize = i) (bsize : b.utf8ByteSize = j)
    (csize : c.utf8ByteSize = k) (dsize : d.utf8ByteSize = n)
    (start : StringLiteralScan.initial i a = x)
    (next : StringLiteralScan.continuation i j b = y)
    (more : StringLiteralScan.continuation (i+j) k c = z)
    (last : StringLiteralScan.continuation (i+j+k) n d = w)
    (joined : stitch x y z w = .ok ts) : lexFour a b c d s = .ok ts := by
  rw [lexFour,ite_eq_left pieces,StringLiteralScan.first_width asize start,
    StringLiteralScan.second_offset asize bsize next,asize,bsize,csize,dsize,more,last,joined]

end JsProof.Test262.DateDefaultRows
