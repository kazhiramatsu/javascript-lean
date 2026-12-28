import ObjectRegExpReferencePlan
import Test262RegExpNameCompile

/-! Flat concatenation with single-atom capture bodies. Enter each
group while scanning left to right, but defer resolution of names
and decimal references until the final capture table is known. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpLink
open Objects
open Values (Text)
open RegExpNames (Names)
open Objects.RegExpLink (Piece)
open RegExpNameGrammar (atom quantify wrap group)
open Objects.RegExpContext (Term)

def single (xs : Text) : Option (Term × Text) := do
  let (q,tail) ← atom [] xs
  return quantify q tail

def term (ns : Names) : Text → Option (Piece × Names × Text)
  | 92 :: 107 :: 60 :: input => do
    let (label,tail) ← RegExpNameGrammar.key input
    return (.named label,ns,tail)
  | 92 :: d :: tail => do
    if 49 ≤ d ∧ d ≤ 57 then
      guard (!tail.head?.any RegExpLabel.digit)
      return (.number (d-48),ns,tail)
    let (q,rest) ← single (92 :: d :: tail)
    return (.term q,ns,rest)
  | 40 :: xs => do
    let (slot,names,body) ← group ns xs
    let (q,41 :: rest) ← single body | none
    let (e,tail) := quantify (wrap q slot) rest
    return (.term e,names,tail)
  | xs => do
    let (q,tail) ← single xs
    return (.term q,ns,tail)

theorem named (ok : term ns (92 :: 107 :: 60 :: input) = some (q,next,tail)) :
    ∃ raw label, input = raw ++ (62 :: tail) ∧ 62 ∉ raw ∧
      RegExpIdentifier.Denotes true raw label ∧ q = .named label ∧ next = ns := by
  obtain ⟨⟨label,rest⟩,parsed,done⟩ := Assign.bind_some_iff.mp ok
  cases done
  obtain ⟨raw,spelling,closed,meaning⟩ := RegExpNameGrammar.spelling parsed
  exact ⟨raw,label,spelling,closed,meaning,rfl,rfl⟩

def sequence : Nat → Names → Text → Option (List Piece × Names)
  | _,ns,[] => some ([],ns)
  | n+1,ns,c :: xs => do
    let (x,more,rest) ← term ns (c :: xs)
    let (ys,final) ← sequence n more rest
    return (x :: ys,final)
  | _,_,_ => none

inductive Sequence : Names → Text → List Piece → Names → Prop
  | empty : Sequence ns [] [] ns
  | more : term ns (c :: xs) = some (x,mid,tail) → Sequence mid tail ys final →
      Sequence ns (c :: xs) (x :: ys) final

theorem sequenced (ok : sequence n ns s = some (xs,final)) : Sequence ns s xs final := by
  induction n generalizing ns s xs with
  | zero =>
    cases s with
    | nil => cases ok;exact .empty
    | cons => cases ok
  | succ n ih =>
    cases s with
    | nil => cases ok;exact .empty
    | cons =>
      obtain ⟨⟨_,_,_⟩,one,rest⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨⟨_,_⟩,more,done⟩ := Assign.bind_some_iff.mp rest
      cases done
      exact .more one (ih more)

end JsProof.Test262.RegExpLink
