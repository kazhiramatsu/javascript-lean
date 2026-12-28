import ObjectRegExpCharacterSet
import Test262RegExpFoldPattern

/-! A forward Unicode-mode sequence of CharacterClass, dot,
CharacterEscape and literal characters with ^ and $ assertions.
An atom is completely decoded before parsing its quantifier. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpCodePoint
open Objects
open RegExpCore (Pattern Class)
open Values (Text)

def atom (dotAll : Bool) : Text → Option (Class × Text)
  | 91 :: rest => RegExpCharacter.set rest
  | 46 :: rest => some (⟨[.atom (.dot dotAll)],false⟩,rest)
  | xs => do
    let (m,tail) ← RegExpCharacter.item false xs
    return (⟨[m],false⟩,tail)

def digits (n : Nat) : Text → Option (Nat × Text)
  | [] => none
  | 125 :: xs => if n ≤ 128 then some (n,xs) else none
  | d :: xs => if 48 ≤ d ∧ d ≤ 57 then digits (n*10+(d-48)) xs else none

def quantify (q : Class) : Text → Option (Pattern × Text)
  | 42 :: xs => some (.times 0 none true (.one q),xs)
  | 43 :: xs => some (.times 1 none true (.one q),xs)
  | 63 :: xs => some (.times 0 (some 1) true (.one q),xs)
  | 123 :: d :: xs => do
    guard (48 ≤ d ∧ d ≤ 57)
    let (n,tail) ← digits (d-48) xs
    return (.times n (some n) true (.one q),tail)
  | xs => some (.one q,xs)

def term (dotAll : Bool) : Text → Option (Pattern × Text)
  | 94 :: xs => some (.position false,xs)
  | 36 :: xs => some (.position true,xs)
  | xs => do
    let (a,rest) ← atom dotAll xs
    quantify a rest

def expression (dotAll : Bool) (p : Pattern) : Nat → Text → Option Pattern
  | _,[] => some p
  | n+1,c :: cs => do
    let (q,tail) ← term dotAll (c :: cs)
    expression dotAll (RegExpSyntax.join p q) n tail
  | _,_ => none

inductive Terms (dotAll : Bool) : Text → Pattern → Pattern → Prop
  | done : Terms dotAll [] p p
  | more : term dotAll (c :: cs) = some (q,tail) →
      Terms dotAll tail (RegExpSyntax.join p q) r → Terms dotAll (c :: cs) p r

theorem terms (ok : expression dotAll p n body = some r) : Terms dotAll body p r := by
  induction n generalizing body p with
  | zero =>
    cases body with
    | nil => cases ok;exact .done
    | cons => cases ok
  | succ n ih =>
    cases body with
    | nil => cases ok;exact .done
    | cons c cs =>
      obtain ⟨⟨q,tail⟩,part,done⟩ := Assign.bind_some_iff.mp ok
      exact .more part (ih done)

theorem pair_quantified (b : Bool) :
    term b [92,117,100,56,48,48,92,117,100,99,48,48,123,50,125] =
      some (.times 2 (some 2) true (.one ⟨[.atom (.literal 0x10000)],false⟩),[]) := rfl

end JsProof.Test262.RegExpCodePoint
