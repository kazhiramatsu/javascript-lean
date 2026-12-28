import Test262RegExpTextCall

/-! A replay boundary between two borrowed RegExp calls. Each equality
checks the complete output heap, including all preceding allocations and
the full store. Hints retain only new nodes and the latest store. Any
earlier mutation that does not agree with the hint fails the equality.
The last goal evaluates every remaining row, even with too few hints. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpBorrowedText.Replay
open Objects
open StringScripts (State World)
open RegExpProtocol (initial)

structure Delta where
  cells : List Object
  store : State
  deriving Lean.ToExpr

variable {α : Type} {run : Action α} {p : Script α} {ds : List Delta} {n : Nat}

def beginAt (p : Script α) (ds : List Delta) : Nat → Option World
  | 0 => install initial p.header
  | n+1 => do
    let h ← install initial p.header
    let part := ds.take (n+1)
    let last ← part.getLast?
    return ⟨h.nodes ++ part.flatMap Delta.cells,last.store⟩

def advance (run : Action α) (p : Script α) (w : Option World) (xs : List α) :=
  w.bind (fun s => execute run p.header s xs)

theorem append (run : Action α) (p : Script α) (w : Option World) (xs ys : List α) :
    advance run p w (xs ++ ys) = advance run p (advance run p w xs) ys := by
  induction xs generalizing w with
  | nil => cases w <;> rfl
  | cons x xs ih =>
    cases w with
    | none => rfl
    | some h =>
      change execute _ _ h ((x::xs) ++ ys) = advance run p (execute run p.header h (x :: xs)) ys
      rw [List.cons_append,execute,execute]
      exact ih (run p.header h x)

def Link (run : Action α) (p : Script α) (ds : List Delta) (n : Nat) :=
  advance run p (beginAt p ds n) ((p.rows.drop n).take 1) = beginAt p ds (n+1)

def Tail (run : Action α) (p : Script α) (ds : List Delta) (n : Nat) :=
  (advance run p (beginAt p ds n) (p.rows.drop n)).isSome = true

theorem next (link : Link run p ds n) (tail : Tail run p ds (n+1)) : Tail run p ds n := by
  have eq : (p.rows.drop n).take 1 ++ p.rows.drop (n+1) = p.rows.drop n := by
    rw [← List.drop_drop,List.take_append_drop]
  unfold Link at link
  unfold Tail
  rw [← eq,append,link]
  exact tail

theorem checked (ok : Tail run p ds 0) : check run p = true := by
  unfold Tail at ok
  rw [List.drop_zero,beginAt,advance] at ok
  unfold check
  cases h : install initial p.header with
  | none => rw [h] at ok;cases ok
  | some => rw [h] at ok;exact ok

/-- Untrusted proposals for the kernel equalities above. -/
def hints (run : Action α) (p : Script α) : Option (List Delta) := do
  let mut h ← install initial p.header
  let mut ds := #[]
  for x in p.rows do
    let u ← run p.header h x
    ds := ds.push (Delta.mk (u.nodes.drop h.nodes.length) u.extra)
    h := u
  return ds.toList

end JsProof.Test262.RegExpBorrowedText.Replay
