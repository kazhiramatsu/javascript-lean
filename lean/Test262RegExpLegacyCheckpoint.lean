import Test262RegExpLegacyMatch

/-! Recheck a block of calls against the actual heap delta and the last
global value. Only the deterministic evaluator can validate a proposed
checkpoint. No rows are skipped, including empty blocks at the end. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpLegacyParts
open Objects
abbrev Program := RegExpLegacyMatch.Program
open RegExpLegacyMatch (Frame Row start run step)
open PrimitiveHome (key)
open RegExpIterator (globalId)

structure Delta where
  nodes : List Object
  prior : Objects.Value
  deriving Lean.ToExpr

def restore (name : Option String) (xs : List Delta) : Option Frame := do
  let first ← start name
  let v := (xs.getLast?.map Delta.prior).getD .undef
  let h ← match name with
    | none => some first.heap
    | some k => GlobalVar.write globalId first.heap (key k) .undef v
  return ⟨v,{h with nodes := h.nodes ++ xs.flatMap Delta.nodes}⟩

def checkpoint (p : Program) (ds : List Delta) : Nat → Option Frame
  | 0 => start p.name
  | n+1 => restore p.name (ds.take (n+1))

def advance (p : Program) (x : Option Frame) (rows : List Row) : Option Frame :=
  x.bind fun t => run p.name t rows

theorem continue_after (p : Program) (x : Option Frame) (rows tail : List Row) :
    advance p x (rows ++ tail) = advance p (advance p x rows) tail := by
  induction rows generalizing x with
  | nil => cases x <;> rfl
  | cons r rs ih =>
    cases x with
    | none => rfl
    | some first =>
      change run _ _ ((r::rs) ++ tail) = advance p (run p.name first (r :: rs)) _
      rw [List.cons_append,run,run]
      exact ih (step p.name first r)

def size := 3

def Step (p : Program) (ds : List Delta) (n : Nat) :=
  advance p (checkpoint p ds n) ((p.rows.drop (n*size)).take size) = checkpoint p ds (n+1)

def Pending (p : Program) (ds : List Delta) (n : Nat) :=
  (advance p (checkpoint p ds n) (p.rows.drop (n*size))).isSome = true

theorem split_at (rows : List Row) (n : Nat) :
    (rows.drop (n*size)).take size ++ rows.drop ((n+1)*size) =
      rows.drop (n*size) := by
  rw [Nat.succ_mul,← List.drop_drop,List.take_append_drop]

theorem resume {p : Program} {ds : List Delta} {n : Nat}
    (exactStep : Step p ds n) (tail : Pending p ds (n+1)) : Pending p ds n := by
  unfold Pending
  rw [← split_at p.rows n,continue_after,exactStep]
  exact tail

theorem checked {p : Program} {ds : List Delta} (ok : Pending p ds 0) :
    RegExpLegacyMatch.check p = true := by
  unfold Pending at ok
  rw [Nat.zero_mul,List.drop_zero,checkpoint,advance] at ok
  unfold RegExpLegacyMatch.check
  cases h : start p.name with
  | none => rw [h] at ok;cases ok
  | some => rw [h] at ok;exact ok

end JsProof.Test262.RegExpLegacyParts
