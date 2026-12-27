import ObjectStringSplitPattern

/-! ECMA-262 (2025) §22.2.7.2 with no flags or captures.
The sticky splitter supplies its anchored one-atom matcher. Here a
failed attempt advances the search by one UTF-16 unit. A success
returns the earliest match with the greedy matcher's full width. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings.FirstPattern
open Values (Text)
open Sticky (Pattern Rule Matched Maximal skip matched)

inductive Result where
  | miss
  | hit (index : Nat) (value : Text)
  deriving Repr, Lean.ToExpr, DecidableEq

def Result.advance : Result → Result
  | .miss => .miss
  | .hit i s => .hit (i+1) s

def scan (r : Rule) : Text → Result
  | [] => .miss
  | c :: rest =>
    if r.atom.accepts c then .hit 0 (c :: rest.take (rest.length - (skip r rest).length))
    else (scan r rest).advance

inductive Attempt (r : Rule) : Text → Result → Prop where
  | exhausted : Attempt r [] .miss
  | retry : r.atom.accepts c = false → Attempt r rest result →
      Attempt r (c :: rest) result.advance
  | found : Matched r (c :: rest) tail →
      Attempt r (c :: rest) (.hit 0 (c :: rest.take (rest.length-tail.length)))

def exec : Pattern → Text → Result
  | .empty,_ => .hit 0 []
  | .rule r,s => scan r s

inductive Executed : Pattern → Text → Result → Prop where
  | empty : Executed .empty s (.hit 0 [])
  | rule : Attempt r s result → Executed (.rule r) s result

variable {s t : Text} {r : Rule} {p : Pattern} {result : Result}

theorem scanned (r : Rule) (s : Text) : Attempt r s (scan r s) := by
  induction s with
  | nil => exact .exhausted
  | cons c rest ih =>
    cases accept : r.atom.accepts c with
    | false => rw [scan,accept];exact .retry accept ih
    | true => rw [scan,accept];exact .found (matched accept rest)

theorem Attempt.exact (proof : Attempt r s result) : scan r s = result := by
  induction proof with
  | exhausted => rfl
  | retry rejected _ ih => rw [scan,rejected,ih];rfl
  | found success => rw [scan,success.exact.1,success.exact.2.1];rfl

theorem exec_iff : exec p s = result ↔ Executed p s result := by
  constructor
  · intro ok
    cases ok
    cases p with
    | empty => exact .empty
    | rule r => exact .rule (scanned r s)
  · intro proof
    cases proof with
    | empty => rfl
    | rule tries => exact tries.exact

theorem Executed.unique (one : Executed p s a) (two : Executed p s b) : a = b :=
  (exec_iff.mpr one).symm.trans (exec_iff.mpr two)

theorem maximalSuffix (ok : Maximal a s t) : s.take (s.length - t.length) ++ t = s := by
  induction ok with
  | endText => rfl
  | stop =>
    rw [Nat.sub_self]
    rfl
  | @step u rest tail _ suffix ih =>
    rw [List.length_cons,Nat.succ_sub suffix.exact.2]
    exact congrArg (List.cons u) ih

theorem matchedSuffix (ok : Matched r (c :: s) t) :
    (c :: s.take (s.length - t.length)) ++ t = c :: s := by
  cases ok with
  | one => rw [Nat.sub_self];rfl
  | many _ _ run => exact congrArg (List.cons _) (maximalSuffix run)

end JsProof.Objects.Strings.FirstPattern
