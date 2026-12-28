import Test262ForwardFailureRun
import Test262NumericText
import Test262Source

/-! Extend the Script scanner only with ASCII letter-only RegExp
literals and fixed-point decimals. Tag them with a leading slash or #
in the word payload. Neither can begin an ordinary word token and
neither passes the identifier check. A quoted string remains a
different token. Comments are handled by the existing scanner. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.ForwardFailure
open JsProof.Test262.Runtime (Tokens Lexeme)

def letter (c : Char) : Bool := ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')

def span (f : Char → Bool) : List Char → List Char × List Char
  | [] => ([],[])
  | c :: rest =>
    if f c then
      let (xs,after) := span f rest
      (c::xs,after)
    else ([],c::rest)

def extra (c : Char) (cs : List Char) : Option (Lexeme × List Char) := do
  if c == '/' then
    let (p,'/'::tail) := span letter cs | none
    guard (!p.isEmpty && !tail.head?.any idPart)
    return (.word (String.ofList ('/'::p)),tail)
  guard (digit c)
  let (integral,'.'::rest) := span digit cs | none
  guard (c != '0' || integral.isEmpty)
  let (fractional,tail) := span digit rest
  guard (!fractional.isEmpty && !tail.head?.any idPart)
  return (.word (String.ofList ('#' :: c :: (integral ++ '.'::fractional))),tail)

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,c::cs => do
    if let some (x,more) := extra c cs then
      return ⟨x,line⟩ :: (← scan n false more)
    let (part,tail) ← Runtime.Lex.read false line c cs
    let ts ← scan n part.after tail
    return part.emit line ts

def lexAll (s : String) : Result Tokens := do
  let cs := bytes s
  let some ts := scan (cs.length+1) true cs
    | reject "syntax" "unsupported Function or Reflect operands"
  return ts

def regexp (x : String) : Option Values.Text := do
  let '/'::p := bytes x | none
  guard (!p.isEmpty && p.all letter)
  return p.map Char.toNat

def decimal (x : String) : Option Values.Number := do
  let '#'::cs := bytes x | none
  let some (.decimal sign value exponent) := NumericText.parse (cs.map Char.toNat) | none
  NumericText.evaluate (some (.decimal sign value exponent))

theorem recovered {name body} (hit : regexp name = some body) :
    ∃ p, bytes name = '/'::p ∧ p.isEmpty = false ∧ p.all letter = true ∧
      body = p.map Char.toNat := by
  unfold regexp at hit
  cases parts : bytes name with
  | nil => rw [parts] at hit; cases hit
  | cons c p =>
    rw [parts] at hit
    split at hit
    · rename_i q eq
      cases eq
      obtain ⟨good,done⟩ := DescriptorScripts.guard_then.mp hit
      cases done
      obtain ⟨seen,allowed⟩ := Bool.and_eq_true_iff.mp good
      rw [Bool.not_eq_true'] at seen
      exact ⟨_,rfl,seen,allowed,rfl⟩
    · cases hit

end JsProof.Test262.ForwardFailure
