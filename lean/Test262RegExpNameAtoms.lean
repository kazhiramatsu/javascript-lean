import ObjectRegExpReferenceNames
import Test262RegExpNamePattern

/-! A restricted grammar of named and numbered captures, word,
space and digit atoms, dot, disjunction and prior named references.
Apply a quantifier only to the immediately preceding complete atom. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpNameGrammar
open Objects
open Values (Text)
open Objects.RegExpContext (Term)
open RegExpNames (Names)
open RegExpIdentifier (Denotes before decode)
open RegExpReferenceNames (indices Single)

abbrev Parsed := Option (Term × Text)
def key (xs : Text) : Option (Text × Text) := do
  let (name,tail) ← before xs
  return (← decode true name,tail)

theorem spelling (ok : key xs = some (name,tail)) :
    ∃ raw, xs = raw ++ (62 :: tail) ∧ 62 ∉ raw ∧ Denotes true raw name := by
  obtain ⟨⟨raw,rest⟩,split,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,valid,last⟩ := Assign.bind_some_iff.mp more
  cases last
  obtain ⟨eq,closed⟩ := RegExpIdentifier.before_exact split
  exact ⟨raw,eq,closed,RegExpIdentifier.decode_iff.mp valid⟩

def ref (names : Names) (input : Text) : Parsed := do
  let (name,tail) ← key input
  return (← RegExpReferenceNames.read name names,tail)

theorem linked (ok : ref ns input = some (term,tail)) :
    ∃ raw name i, input = raw ++ (62 :: tail) ∧ 62 ∉ raw ∧ Denotes true raw name ∧
      Single name ns i ∧ term = .back i := by
  obtain ⟨⟨_,_⟩,found,more⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,named,last⟩ := Assign.bind_some_iff.mp more
  cases last
  obtain ⟨raw,exactName,closed,decoded⟩ := spelling found
  obtain ⟨i,only,rfl⟩ := RegExpReferenceNames.read_iff.mp named
  exact ⟨raw,_,i,exactName,closed,decoded,only,rfl⟩

def classAtom (part : RegExpCore.Member) (invert : Bool) : Term :=
  .basic (.one ⟨[part],invert⟩)

def atom (names : Names) : Text → Parsed
  | [] => none
  | 92 :: 107 :: 60 :: tail => ref names tail
  | 92 :: 119 :: tail => some (classAtom (.atom .wordChar) false,tail)
  | 92 :: 87 :: tail => some (classAtom (.atom .wordChar) true,tail)
  | 92 :: 100 :: tail => some (classAtom (.atom .digit) false,tail)
  | 92 :: 68 :: tail => some (classAtom (.atom .digit) true,tail)
  | 92 :: 115 :: tail => some (classAtom .space false,tail)
  | 92 :: 83 :: tail => some (classAtom .space true,tail)
  | c :: cs => do return (.basic (← RegExpLabel.single c),cs)

def quantified (p : Term) (lo : Nat) (hi : Option Nat) : Text → Term × Text
  | 63 :: tail => (.times lo hi false p,tail)
  | tail => (.times lo hi true p,tail)

def quantify (p : Term) : Text → Term × Text
  | 42 :: tail => quantified p 0 none tail
  | 43 :: tail => quantified p 1 none tail
  | 63 :: tail => quantified p 0 (some 1) tail
  | 123 :: n :: 125 :: tail =>
    if 48 ≤ n ∧ n ≤ 57 then quantified p (n-48) (some (n-48)) tail
    else (p,123 :: n :: 125 :: tail)
  | xs => (p,xs)

def append : Term → Term → Term
  | .basic .empty,q => q
  | p,q => .seq p q

end JsProof.Test262.RegExpNameGrammar
