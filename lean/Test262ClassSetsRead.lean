import Test262ClassSets

/-!
This reader proposes a printable tree. The certificate checks its entire
rendering against the source and independently proves all test outcomes.
A malformed Unicode escape or a skipped token cannot survive that check.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.ClassSets
open RegExp.Sets

private def operands : List Operand :=
  [.underscore,.range,.digit,.hexDigit,.keycap,.alternatives]

private def patterns : List Pattern :=
  operands.flatMap fun l =>
    ([.union,.intersection,.difference] : List RegExp.Sets.Op).flatMap fun op =>
      operands.map fun r => ⟨l,op,r⟩

private def number (digits : List Char) :=
  digits.foldl (fun n c => n*16 + (if c ≤ '9' then c.toNat - 48 else c.toNat - 55)) 0

private def fragment (s : String) : List Nat :=
  match s.toList with
  | '{' :: more =>
    let digits := more.takeWhile (· != '}')
    number (digits.take 6) :: (more.drop (digits.length+1)).map Char.toNat
  | digits => number (digits.take 4) :: (digits.drop 4).map Char.toNat

private def value (s : String) : List Nat :=
  match s.splitOn "\\u" with
  | [] => []
  | hd :: tl => hd.toList.map Char.toNat ++ tl.flatMap fragment

private def quotes : List String → List (List Nat)
  | _ :: item :: rest => value item :: quotes rest
  | _ => []

def propose (body : String) : Option Program := do
  let [head,strings] := body.splitOn "\n  matchStrings: " | none
  let [yes,no] := strings.splitOn "\n  nonMatchStrings: " | none
  let [_,rest] := head.splitOn "regExp: /^" | none
  let [pat,_] := rest.splitOn "+$/v," | none
  let p ← patterns.find? fun p => pattern p == pat
  return ⟨p,quotes (yes.splitOn "\""),quotes (no.splitOn "\"")⟩

def candidate (body : String) : Bool :=
  match propose body with
  | none => false
  | some s => s.source == body && s.check

end JsProof.Test262.ClassSets
