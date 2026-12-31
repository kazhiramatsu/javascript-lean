import Test262ArgumentIsolation
import Test262RegExpNameMatchSource

/-! The declaration scanner must agree with the unsplit scanner for every continuation. Newline delimiters are consumed as ordinary source bytes. The balanced spelling proof links these very bytes to the input. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentIsolation
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open DescriptorScripts (Statement Expr)
open ArgumentScripts (Frame Steps)
open GeneratorMeta (unpack repack)
open JsProof.Test262.Runtime (Tokens Lexeme)
open SmScanner (Piece Scanned)
open RegExpNameParts (join Spells)

def textOf (ps : List Piece) := join (ps.map Piece.text)
def tokenList : List Piece → Tokens
  | [] => []
  | p::ps => p.tokens ++ tokenList ps

structure OpenPart (line : Bool) (p : Piece) : Prop where
  noEscape : plain p.text = true
  preserved : p.lf = false
  newline : p.out = true
  scanned : p.Verified scheme line

structure EndPart (p : Piece) : Prop where
  noEscape : plain p.text = true
  preserved : p.lf = false
  scanned : p.Finished scheme true

def Sound (line : Bool) (ps : List Piece) :=
  plain (textOf ps) = true ∧ Scanned scheme line (textOf ps) (tokenList ps)

theorem no_escape {a b} (left : plain a = true) (right : plain b = true) :
    plain (a ++ b) = true := by
  unfold plain at *
  rw [SmScanner.bytes_append,List.all_append,left,right]
  rfl

theorem sound_last {p} (ok : EndPart p) : Sound true [p] := by
  have source : textOf [p] = p.text := RegExpNameParts.text_end _
  unfold Sound
  rw [source,tokenList,tokenList,List.append_nil]
  exact ⟨ok.noEscape,SmScanner.Piece.endOfInput ok.scanned⟩

theorem sound_next {line p ps} (ok : OpenPart line p) (tail : Sound true ps) :
    Sound line (p::ps) := by
  have next : p.next = true := by rw [SmScanner.Piece.next,ok.preserved,ok.newline];rfl
  have scanned : Scanned scheme p.next (textOf ps) (tokenList ps) := by
    rw [next];exact tail.2
  have more := SmScanner.Piece.join ok.scanned scanned
  unfold SmScanner.Piece.before SmScanner.Piece.gap at more
  rw [ok.preserved] at more
  exact ⟨no_escape ok.noEscape tail.1,more⟩

theorem exact_source {ps s} (ok : Sound false ps) (binding : Spells (ps.map Piece.text) s) :
    lexAll s = .ok (tokenList ps) := by
  have eq : s = textOf ps := binding.exact
  rw [eq,lexAll,ite_eq_left ok.1]
  exact SmScanner.lexical ok.2

end JsProof.Test262.ArgumentIsolation
