import Test262UnicodeSpelling

/-!
Untrusted compression for generated declarations. Only the proposed
booleans and natural numbers are quoted. Even a different proposal
generator must satisfy both the kernel's text equality and the interval
proof. This reader is not a general IdentifierName parser.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.Unicode

private def value (digit : Char) : Nat :=
  if digit ≤ '9' then digit.toNat - 48 else digit.toNat - 55

private def four (a b c d : Char) : Nat :=
  ((value a * 16 + value b) * 16 + value c) * 16 + value d

private def collect (acc : List Nat) : List Char → List Nat
  | [] => acc.reverse
  | '\\' :: 'u' :: '{' :: a :: b :: c :: d :: e :: '}' :: rest =>
    collect ((value a * 65536 + four b c d e)::acc) rest
  | '\\' :: 'u' :: '{' :: a :: b :: c :: d :: e :: f :: '}' :: rest =>
    collect (((value a * 16 + value b) * 65536 + four c d e f)::acc) rest
  | '\\' :: 'u' :: a :: b :: c :: d :: rest => collect (four a b c d :: acc) rest
  | c :: cs => collect (if c.toNat < 128 then acc else c.toNat :: acc) cs

private def group (start distance : Nat) (rev : Runs) : List Nat → Runs
  | [] => ((start,distance)::rev).reverse
  | n :: ns =>
    if start + distance + 1 == n then group start (distance+1) rev ns
    else group n 0 ((start,distance)::rev) ns

def propose (text : String) : Option Proposal := do
  let n :: ns := collect [] text.toList | none
  let fields := text.startsWith "\n\nclass _ {\n"
  let part := text.startsWith (if fields then "\n\nclass _ {\n  #_" else "\n\nvar _")
  return ⟨⟨fields,part,text.contains "\\u"⟩,group n 0 [] ns⟩

def candidate (text : String) : Bool :=
  match propose text with
  | none => false
  | some p => p.ok && p.text == text

end JsProof.Test262.Unicode
