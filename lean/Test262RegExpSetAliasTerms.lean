import ObjectRegExpPropertyExec

/-! Property escapes in the u grammar require an entire exact alias.
The matched code points come from the same entry as that alias. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSetAlias
open Values (Text)
open Objects.RegExpProperty (Term resolve resolved spelling)

def word : Text → Text → Option (Text × Text)
  | _,[] => none
  | rev,125 :: rest => some (rev.reverse,rest)
  | rev,c :: rest => word (c :: rev) rest

theorem spelling_exact (ok : word rev source = some (name,tail)) :
    rev.reverse ++ source = name ++ 125 :: tail := by
  induction source generalizing rev with
  | nil => cases ok
  | cons c rest ih =>
    by_cases b : c = 125
    · subst c;rw [word] at ok;cases ok;rfl
    · rw [word] at ok
      next =>
        have step := ih ok
        rw [List.reverse_cons,List.append_assoc] at step
        exact step
      next => exact b

def property : Text → Option (Term × Text)
  | 92 :: k :: 123 :: cs => do
    guard (k = 112 ∨ k = 80)
    let (s,t) ← word [] cs
    let key ← resolve s
    return (.property key (decide (k = 80)),t)
  | _ => none

theorem property_exact (ok : property s = some (a,t)) :
    ∃ k neg name, a = Term.property k neg ∧ name ∈ k.entry.names ∧
      s = 92 :: (if neg then 80 else 112) :: 123 :: (spelling name ++ 125 :: t) := by
  unfold property at ok
  split at ok
  next m cs =>
    dsimp only [guard] at ok
    split at ok
    next marker =>
      obtain ⟨_,_,more⟩ := Objects.Assign.bind_some_iff.mp ok
      obtain ⟨⟨v,u⟩,found,more⟩ := Objects.Assign.bind_some_iff.mp more
      obtain ⟨key,accepted,done⟩ := Objects.Assign.bind_some_iff.mp more
      cases done
      obtain ⟨name,mem,same⟩ := resolved accepted
      have exactName : cs = v ++ 125 :: u := spelling_exact found
      dsimp only at same
      rw [same] at exactName
      refine ⟨key,_,name,rfl,mem,?_⟩
      rw [exactName]
      rcases marker with rfl|rfl <;> rfl
    next => cases ok
  next => cases ok

def plain (c : Nat) := decide (32 ≤ c ∧ c ≤ 126 ∧
  c ≠ 45 ∧ c ≠ 91 ∧ c ≠ 92 ∧ c ≠ 93 ∧ c ≠ 94)

def element (unicode : Bool) : Text → Option (Term × Text)
  | 92 :: 47 :: t => some (.point 47,t)
  | c :: t => if plain c then some (.point c,t)
    else if unicode then property (c :: t) else none
  | [] => none

end JsProof.Test262.RegExpSetAlias
