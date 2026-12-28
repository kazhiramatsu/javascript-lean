import ObjectRegExpCharacterValue

/-! A single-level Unicode class consumes decoded characters.
Range endpoints must be characters. A character class escape may
appear alone in a union but cannot form either range endpoint. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpCharacter
open Values (Text)
open RegExpCore (Class Member)

def item (inside : Bool) : Text → Option (Member × Text)
  | 92 :: 83 :: tail => some (.except .space,tail)
  | 92 :: 115 :: tail => some (.space,tail)
  | 92 :: 68 :: tail => some (.except (.atom .digit),tail)
  | 92 :: 100 :: tail => some (.atom .digit,tail)
  | 92 :: 87 :: tail => some (.except (.atom .wordChar),tail)
  | 92 :: 119 :: tail => some (.atom .wordChar,tail)
  | xs => do
    let (u,rest) ← read inside xs
    return (.atom (.literal u),rest)

def part (xs : Text) : Option (Member × Text) := do
  let (first,tail) ← item true xs
  match tail with
  | 45 :: rest => do
    let .atom (.literal a) := first | none
    let (b,t) ← read true rest
    if a ≤ b then some (.range a b,t) else none
  | _ => some (first,tail)

def parts : Nat → Text → Option (List Member × Text)
  | 0,_ => none
  | n+1,xs => match xs with
    | 93 :: tail => some ([],tail)
    | _ => do
      let (entry,tail) ← part xs
      let (entries,rest) ← parts n tail
      return (entry :: entries,rest)

def set (xs : Text) : Option (Class × Text) := do
  let (inverted,tail) := match xs with
    | 94 :: rest => (true,rest)
    | _ => (false,xs)
  let (members,rest) ← parts tail.length tail
  return (⟨members,inverted⟩,rest)

theorem interval (parsed : part xs = some (.range a b,tail)) :
    ∃ rest, item true xs = some (.atom (.literal a),45 :: rest) ∧
      read true rest = some (b,tail) ∧ a ≤ b := by
  obtain ⟨⟨m,t⟩,first,rest⟩ := Assign.bind_some_iff.mp parsed
  dsimp only at rest
  split at rest
  next more =>
    split at rest
    next low =>
      obtain ⟨⟨u,v⟩,second,done⟩ := Assign.bind_some_iff.mp rest
      dsimp only at done
      split at done
      next le =>
        cases done
        exact ⟨more,first,second,le⟩
      next => cases done
    next => cases rest
  next =>
    cases rest
    unfold item at first
    split at first <;> try cases first
    obtain ⟨⟨_,_⟩,_,done⟩ := Assign.bind_some_iff.mp first
    cases done

inductive Parsed : Text → List Member → Text → Prop
  | stop : Parsed (93 :: tail) [] tail
  | more : part xs = some (m,ys) → Parsed ys ms tail → Parsed xs (m :: ms) tail

theorem parsed (ok : parts n xs = some (members,tail)) : Parsed xs members tail := by
  induction n generalizing xs members with
  | zero => cases ok
  | succ n ih =>
    unfold parts at ok
    split at ok
    next => cases ok; exact .stop
    next =>
      obtain ⟨⟨m,ys⟩,read,rest⟩ := Assign.bind_some_iff.mp ok
      obtain ⟨⟨ms,zs⟩,next,done⟩ := Assign.bind_some_iff.mp rest
      cases done
      exact .more read (ih next)

end JsProof.Objects.RegExpCharacter
