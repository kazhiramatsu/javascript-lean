import ObjectKeyedCombineRules

/-!
The result has canonical keys, stable insertion order and unique entries.
No late mutation of the receiver can invalidate an earlier snapshot.
These properties hold even when user code changes the live table on
another call, returns duplicates or produces a negative zero.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Keyed
open Values

namespace Combine
def Answer.good (reg : Registered) : Answer → Prop
  | .truth _ => True
  | .built xs => Valid reg .set xs

def Point.good (reg : Registered) : Point → Prop
  | .start _ => False
  | .ask _ acc | .pull acc => Valid reg .set acc
  | .done a => a.good reg

variable {reg : Registered} {before after xs : Table} {S : Type} {o : Hooks S} {op : Op}
  {s t z : S} {p q : Point} {a : Answer} {k v : Value}

theorem zero_key : canonical (.primitive (.number ((Number.ofNat 0).negate))) =
    .primitive (.number (.ofNat 0)) := by rfl

theorem inserted (ok : Valid reg .set xs) (k : Value) : Valid reg .set (insertKey k xs) :=
  ok.write ⟨key_fixed (k := k) rfl,fun _ => rfl⟩

theorem duplicate (ok : Valid reg .set xs) (hit : lookup (canonical k) xs = some v) :
    insertKey k xs = xs := ok.duplicate_set rfl hit

theorem ordered (miss : lookup (canonical k) xs = none) :
    insertKey k xs = xs ++ [some ⟨canonical k,canonical k⟩] := append_fresh miss _

theorem seed_good (op : Op) (start : Valid reg .set before) (later : Valid reg .set after) :
    Valid reg .set (seed op before after) := by
  cases op <;> first | exact start | exact later | exact True.intro

theorem result_good (op : Op) (ok : Valid reg .set xs) : (finish op xs).good reg := by
  cases op <;> first | exact ok | exact True.intro

theorem asked_good (op : Op) (i : Nat) (ok : Valid reg .set xs) (k : Value) (b : Bool) :
    (asked op i xs k b).good reg := by
  cases op <;> cases b <;>
    first | exact ok | exact ok.erase k | exact inserted ok k | exact True.intro

theorem pulled_good (op : Op) (k : Value) (live : Table) (ok : Valid reg .set xs) :
    Valid reg .set (pulled op k live xs) := by
  cases op with
  | difference => exact ok.erase (canonical k)
  | union => exact inserted ok k
  | intersection =>
    rw [pulled]
    split
    · exact inserted ok k
    · exact ok
  | symmetricDifference =>
    rw [pulled]
    split
    · exact ok.erase (canonical k)
    · exact inserted ok k
  | _ => exact ok

theorem step_good (one : Step o op s t q p) (ok : p.good reg) : q.good reg := by
  cases p with
  | start _ => cases ok
  | done _ => cases one
  | ask _ _ =>
    rcases one with ⟨_,rfl,_⟩|⟨_,_,_,_,_,rfl⟩
    · exact result_good _ ok
    · exact asked_good _ _ ok _ _
  | pull _ =>
    rcases one with ⟨_,rfl⟩|⟨_,_,_,rfl⟩|⟨_,_,_,_,_,rfl⟩
    · exact result_good _ ok
    · exact pulled_good _ _ _ ok
    · exact True.intro

theorem Runs.continue_good (ok : Runs o op s p a z) (start : p.good reg) : a.good reg := by
  induction ok with
  | endOf => exact start
  | more one _ ih => exact ih (step_good one start)

theorem Runs.valid {m : Size} (ok : Runs o op s (.start m) a z)
    (start : Valid reg .set (o.data s))
    (later : ∀ t, o.keys s = some t → Valid reg .set (o.data t)) : a.good reg := by
  cases ok with
  | more one rest =>
    apply rest.continue_good
    rw [Step] at one
    split at one
    · obtain ⟨rfl,_⟩ := one;exact True.intro
    · obtain ⟨rfl,_⟩ := one;exact seed_good _ start start
    · obtain ⟨got,rfl⟩ := one;exact seed_good _ start (later _ got)

theorem close_on_break (got : o.next s = some (some k,t)) (early : breaks op k (o.data t) = true)
    (xs : Table) : Step o op s z q (.pull xs) ↔
      o.close t = some z ∧ q = .done (.truth false) := by
  constructor
  · intro one
    rcases one with ⟨next,_⟩|⟨_,next,skip,_⟩|⟨_,_,next,_,closed,done⟩ <;> rw [got] at next
    · cases next
    · cases next;rw [early] at skip;cases skip
    · cases next;exact ⟨closed,done⟩
  · rintro ⟨closed,done⟩
    exact .inr (.inr ⟨_,_,got,early,closed,done⟩)

end Combine

end JsProof.Objects.Keyed
