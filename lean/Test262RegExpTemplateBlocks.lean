import Test262RegExpTemplateScan

/-! Four independently checked template scans. Every nonempty
continuation starts with a line terminator. Combination checks
restricted tokens at every join and preserves absolute byte offsets. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpTemplateBlocks
open RegExpTemplateScan (initial continuation combine)

structure Pieces where
  a : String
  b : String
  c : String
  d : String
  deriving Lean.ToExpr

def split (s : String) : Pieces :=
  let (x,y) := ArrayScan.chunks s
  let (a,b) := ArrayScan.chunks x
  let (c,d) := ArrayScan.chunks y
  ⟨a,b,c,d⟩

def Pieces.source (p : Pieces) := (p.a ++ p.b) ++ (p.c ++ p.d)
structure Widths where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  abcOffset : Nat
  abcdOffset : Nat
  deriving Lean.ToExpr

def Pieces.widths (p : Pieces) : Widths :=
  let offset := p.a.utf8ByteSize + p.b.utf8ByteSize
  ⟨p.a.utf8ByteSize,p.b.utf8ByteSize,p.c.utf8ByteSize,p.d.utf8ByteSize,
   offset,offset + p.c.utf8ByteSize⟩

def Pieces.left (p : Pieces) (w : Widths) := initial w.a p.a
def Pieces.middle (p : Pieces) (w : Widths) := continuation w.a w.b p.b
def Pieces.right (p : Pieces) (w : Widths) := continuation w.abcOffset w.c p.c
def Pieces.last (p : Pieces) (w : Widths) := continuation w.abcdOffset w.d p.d

def together (a b c d : Option Lex.Tokens) : Result Lex.Tokens := do
  let x ← combine a b
  let y ← combine (some x) c
  combine (some y) d

def lexCut (p : Pieces) (s : String) :=
  if s = p.source then together (p.left p.widths) (p.middle p.widths)
    (p.right p.widths) (p.last p.widths)
  else reject "syntax" "mismatched template pieces"

def lexAll (s : String) := lexCut (split s) s

theorem lex_stages {p : Pieces} {s : String} {ts : Lex.Tokens}
    (whole : s = p.source) (sizes : p.widths = w)
    (first : p.left w = a) (second : p.middle w = b)
    (third : p.right w = c) (fourth : p.last w = d)
    (joined : together a b c d = .ok ts) :
    lexCut p s = .ok ts := by
  rw [lexCut,ite_eq_left whole,sizes,first,second,third,fourth,joined]

end JsProof.Test262.RegExpTemplateBlocks
