import Test262RegExpModifierPattern
import Test262RegExpFlagEntriesScan

/-! A physical-line reader. Fixed dynamic source is itself lexed as a
return of an empty group literal. The named grammar below is deliberately
closed under the small set of declarations it recognizes. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
namespace JsProof.Test262.RegExpInstanceStorage
open Values (Text)
open TypedArrayBrands (Tokens)

def atom (line : Bool) (c : Char) (cs : List Char) : Option (Lex.Kind × Nat × List Char) :=
  if c = '>' then some (.word ">",1,cs) else RegExpFlagEntriesScan.atom line c cs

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

def lex (s : String) : Option Tokens := do
  let cs := bytes s
  guard (!cs.contains '\n' && StringLiteralScan.compatible cs)
  let ts ← scan 0 false [] s.utf8ByteSize cs
  guard (RegExpArrowScan.permitted ts)
  return ts.map Lex.Token.kind

def payload := "return /(?:)/;"

def functionBody : Tokens → Option String
  | [.word "return",.word spelling,.semi] => some spelling
  | _ => none

theorem parsed_function :
    lex payload = some [.word "return",.word "/(?:)/",.semi] := rfl

inductive Source where
  | empty
  | literal (spelling : String)
  | dynamic (code : Text)
  deriving Repr, Lean.ToExpr

def Source.pattern : Source → Option Objects.RegExpFault.Input
  | .empty => some ⟨[],none⟩
  | .literal spelling => RegExpModifier.spelling spelling
  | .dynamic code => do
    guard (code = Assignments.ascii payload)
    RegExpModifier.spelling (← functionBody (← lex payload))

def Source.parse (src : Source) := src.pattern.bind RegExpModifier.compile

theorem fixed (ok : Source.pattern (.dynamic code) = some x) :
    code = Assignments.ascii payload ∧ RegExpModifier.spelling "/(?:)/" = some x := by
  by_cases yes : code = Assignments.ascii payload
  · cases yes; exact ⟨rfl,ok⟩
  · have missing : Source.pattern (.dynamic code) = none := by
      unfold Source.pattern
      simp only [guard,yes,↓reduceIte]
      rfl
    rw [missing] at ok
    cases ok

end JsProof.Test262.RegExpInstanceStorage
