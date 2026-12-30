import Test262RegExpGuardedRead

/-! Each cell block is a compact suggestion. Equality of the complete
heap rules out edits to preceding allocations. Tail checks every item
remaining even when the list of hints is short. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpGuarded.Replay
open Objects
open StringScripts (State World)

structure Delta where
  cells : List Object
  store : State
  deriving Lean.ToExpr

variable {p : Program} {ds : List Delta} {n : Nat}

def beginAt (p : Program) (ds : List Delta) : Nat → Option World
  | 0 => (fresh initial p.literal).map Prod.snd
  | n+1 => do
    let (_,h) ← fresh initial p.literal
    let part := ds.take (n+1)
    let last ← part.getLast?
    return ⟨h.nodes ++ part.flatMap Delta.cells,last.store⟩

def advance (p : Program) (w : Option World) (xs : List Item) :=
  (fresh initial p.literal).bind (fun a => w.bind (fun s => execute a.1 s xs))

theorem append (p : Program) (w : Option World) (xs ys : List Item) :
    advance p w (xs ++ ys) = advance p (advance p w xs) ys := by
  unfold advance
  cases fresh initial p.literal with
  | none => rfl
  | some a =>
    dsimp only [Bind.bind,Option.bind]
    induction xs generalizing w with
    | nil => cases w <;> rfl
    | cons x xs ih =>
      cases w with
      | none => rfl
      | some h =>
        change execute _ h ((x::xs) ++ ys) = (execute a.1 h (x :: xs)).bind (fun t => execute a.1 t ys)
        rw [List.cons_append,execute,execute]
        exact ih (step a.1 h x)

def Link (p : Program) (ds : List Delta) (n : Nat) :=
  advance p (beginAt p ds n) ((p.rows.drop n).take 1) = beginAt p ds (n+1)

def Tail (p : Program) (ds : List Delta) (n : Nat) :=
  (advance p (beginAt p ds n) (p.rows.drop n)).isSome = true

theorem next (link : Link p ds n) (tail : Tail p ds (n+1)) : Tail p ds n := by
  have eq : (p.rows.drop n).take 1 ++ p.rows.drop (n+1) = p.rows.drop n := by
    rw [← List.drop_drop,List.take_append_drop]
  unfold Link at link
  unfold Tail
  rw [← eq,append,link]
  exact tail

theorem checked (ok : Tail p ds 0) : check p = true := by
  unfold Tail at ok
  rw [List.drop_zero,beginAt,advance] at ok
  unfold check
  cases h : fresh initial p.literal with
  | none => rw [h] at ok;cases ok
  | some => rw [h] at ok;exact ok

def hints (p : Program) : Option (List Delta) := do
  let (x,start) ← fresh initial p.literal
  let mut h := start
  let mut ds := #[]
  for row in p.rows do
    let u ← step x h row
    ds := ds.push (Delta.mk (u.nodes.drop h.nodes.length) u.extra)
    h := u
  return ds.toList

end JsProof.Test262.RegExpGuarded.Replay
