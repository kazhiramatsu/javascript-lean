import Test262RegExpWideBound

/-! Read an ASCII alphanumeric character followed by an exact,
lower-bounded or bounded quantifier. Keep the optional lazy marker.
Bounds are mathematical values even for the largest safe integer. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpWide
open Values (Text)
open Objects.RegExpWide (Rule)
open Objects.RegExpCore (Class Limit)

def atom (c : Nat) : Class := ⟨[.atom (.literal c)],false⟩

def symbol (c : Nat) := decide (48 ≤ c ∧ c ≤ 57 ∨ 65 ≤ c ∧ c ≤ 90 ∨ 97 ≤ c ∧ c ≤ 122)

def upper (lo : Nat) : Text → Option (Option Nat × Text)
  | 125 :: tail => some (some lo,tail)
  | 44 :: 125 :: tail => some (none,tail)
  | 44 :: xs => do
    let (hi,125 :: tail) ← number xs | none
    return (some hi,tail)
  | _ => none

def marker : Text → Option Bool
  | [] => some true
  | [63] => some false
  | _ => none

def mode : Text → Option Bool
  | [] => some false
  | [117] => some true
  | _ => none

def compile (s f : Text) : Option Rule := do
  let c :: 123 :: ds := s | none
  guard (symbol c)
  let (lo,next) ← number ds
  let (hi,tail) ← upper lo next
  let greedy ← marker tail
  let unicode ← mode f
  let p : Rule := ⟨atom c,lo,hi,greedy,unicode⟩
  if p.ordered then return p else none

structure Decoded (s f : Text) (p : Rule) : Prop where
  bounds : ∃ c ds next tail,
    s = c :: 123 :: ds ∧ symbol c = true ∧ p.atom = atom c ∧
    number ds = some (p.lo,next) ∧ upper p.lo next = some (p.hi,tail) ∧
    marker tail = some p.greedy
  flags : mode f = some p.unicode
  ordered : Limit p.lo p.hi

theorem decoded (ok : compile s f = some p) : Decoded s f p := by
  unfold compile at ok
  split at ok
  next c ds =>
    obtain ⟨_,checked,more⟩ := Objects.Assign.bind_some_iff.mp ok
    obtain ⟨⟨lo,next⟩,minimum,more⟩ := Objects.Assign.bind_some_iff.mp more
    obtain ⟨⟨hi,tail⟩,maximum,more⟩ := Objects.Assign.bind_some_iff.mp more
    obtain ⟨g,last,more⟩ := Objects.Assign.bind_some_iff.mp more
    obtain ⟨u,flags,done⟩ := Objects.Assign.bind_some_iff.mp more
    dsimp only at done
    split at done
    next range =>
      cases done
      unfold guard at checked
      split at checked
      next yes =>
        exact ⟨⟨_,_,_,_,rfl,yes,rfl,minimum,maximum,last⟩,flags,
          Objects.RegExpWide.ordered_iff.mp range⟩
      next => cases checked
    next => cases done
  next => cases ok

theorem min_bound (ok : Decoded s f p) : p.lo ≤ Objects.ArraySearch.limit := by
  obtain ⟨_,_,_,_,_,_,_,minimum,_⟩ := ok.bounds
  obtain ⟨_,_,_,_,_,bound,_⟩ := number_exact minimum
  exact bound

end JsProof.Test262.RegExpWide
