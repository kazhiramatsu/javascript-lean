import ObjectRegExpSetExec

/-! Restricted ClassSetOperands. A quoted word consists of
letters, including the four non-ASCII letters in the fold table.
A property escape is accepted only with an exact supported name. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSetFold
open Values (Text)
open Objects.RegExpSetFold (Property Atom)

def letter (c : Nat) :=
  decide ((65 ≤ c ∧ c ≤ 90) ∨ (97 ≤ c ∧ c ≤ 122) ∨
    c = 0x017f ∨ c = 0x212a ∨ c = 0x00c9 ∨ c = 0x00e9)

def word : Text → Text → Option (Text × Text)
  | _,[] => none
  | xs,125 :: t => if xs.isEmpty then none else some (xs.reverse,t)
  | xs,c :: t => if letter c then word (c :: xs) t else none

def name : Text → Option (Property × Text)
  | 65 :: 83 :: 67 :: 73 :: 73 :: 125 :: t => some (.ascii,t)
  | 65 :: 110 :: 121 :: 125 :: t => some (.any,t)
  | 103 :: 99 :: 61 :: 76 :: 117 :: 125 :: t => some (.upper,t)
  | _ => none

def property : Text → Option (Atom × Text)
  | 92 :: k :: 123 :: t => do
    guard (k = 112 ∨ k = 80)
    let (p,tail) ← name t
    return (.property p (decide (k = 80)),tail)
  | _ => none

def operand : Text → Option (Atom × Text)
  | 92 :: 113 :: 123 :: t => do
    let (s,tail) ← word [] t
    return (.word s,tail)
  | c :: t => if letter c then some (.word [c],t) else property (c :: t)
  | [] => none

theorem property_spec (ok : property s = some (a,t)) :
    ∃ p neg, a = .property p neg ∧ a.width = 1 := by
  unfold property at ok
  split at ok
  · obtain ⟨_,_,rest⟩ := Objects.Assign.bind_some_iff.mp ok
    obtain ⟨⟨p,_⟩,_,last⟩ := Objects.Assign.bind_some_iff.mp rest
    cases last
    exact ⟨p,_,rfl,rfl⟩
  · cases ok

end JsProof.Test262.RegExpSetFold
