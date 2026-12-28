import Test262RegExpArguments

/-! ECMA-262 (2025) §22.2.6.11. A functional replacer sees a raw,
optional groups value as its final argument. An explicit null is
present, undefined absent, and an object keeps its identity. This
holds for any number of matched or unmatched captures. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpGroups
open Objects
open Values (Text)
open RegExpReplace (Material parameters argument)
open Arguments (atIndex)

def final (s : Text) (m : Material) : Objects.Value :=
  if m.groups = .undef then .primitive (.text s) else m.groups

theorem after_prefix (xs : List Objects.Value) (tail : List Objects.Value) (i : Nat) :
    atIndex (xs ++ tail) (xs.length + i) = atIndex tail i := by
  induction xs with
  | nil => rw [List.nil_append,List.length_nil,Nat.zero_add]
  | cons x xs ih =>
    rw [List.cons_append,List.length_cons,Nat.succ_add,atIndex]
    exact ih

theorem last (s : Text) (m : Material) :
    atIndex (parameters s m) ((parameters s m).length-1) = some (final s m) := by
  let start : List Objects.Value := .primitive (.text m.matched) :: m.captures.map argument
  let tail : List Objects.Value := [.primitive (.number (.ofNat m.position)),.primitive (.text s)]
  have parts : parameters s m = start ++
      (if m.groups = .undef then tail else tail ++ [m.groups]) := rfl
  rw [parts,final]
  split
  · rw [List.length_append,show tail.length = 2 from rfl]
    exact after_prefix start tail 1
  · rw [List.length_append,show (tail ++ [m.groups]).length = 3 from rfl]
    exact after_prefix start (tail ++ [m.groups]) 2

theorem last_descriptor {s : Text} {m : Material}
    (small : (parameters s m).length ≤ Arrays.maxLength) :
    (Arguments.visible 0 (parameters s m)).own (Assign.indexKey ((parameters s m).length-1)) =
      some (.fresh (final s m)) := by
  have pos : 0 < (parameters s m).length := by
    rw [RegExpReplace.arity]
    split <;> exact Nat.zero_lt_succ _
  have lt := Nat.lt_of_lt_of_le (Nat.sub_lt pos (Nat.zero_lt_succ 0)) small
  rw [Arguments.initial_index _ _ _ small lt,last]
  rfl

end JsProof.Test262.RegExpGroups
