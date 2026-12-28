import ObjectRegExpWalk

/-! Context-sensitive non-Unicode RegExpBuiltinExec. Reuse the
same support checks, cursor conversion, strict Set, result creation
and lastIndex error handling as RegExpCore. The header carries only
mode and capture-count fields for those operations. The matcher
always comes from the actual parsed term and the original subject. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpContext
open Values (Text Number)
open RegExpCore (Code Hit AnswerId last supported commit Committed commit_iff)
open RegExpUnit (Ops)
open Outcome (after Follows)

structure Rule where
  body : Term
  count : Nat
  global : Bool
  sticky : Bool
  modes : Modes
  deriving Repr, DecidableEq, Lean.ToExpr

def Rule.header (p : Rule) : Code :=
  ⟨.empty,p.count,p.global,p.sticky,if p.body.caseSensitiveOnly then p.modes.fold else true⟩

def Rule.search (p : Rule) (s : Text) (v : Number) :=
  let i := p.header.start v
  if i ≤ s.length then walk (compile s p.modes p.body) p.sticky i (s.drop i) else none

def Rule.Selected (p : Rule) (s : Text) (v : Number) (r : Option Hit) :=
  let i := p.header.start v
  if i ≤ s.length then Tried (compile s p.modes p.body) p.sticky i (s.drop i) r else r = none

variable {p : Rule} {s : Text} {r : Option Hit}

theorem search_iff : p.search s v = r ↔ p.Selected s v r := by
  unfold Rule.search Rule.Selected
  dsimp only
  split
  · exact walk_iff
  · exact eq_comm

theorem bounded (ok : p.Selected s v r) : last r ≤ s.length := by
  cases r with
  | none => exact Nat.zero_le _
  | some a =>
    unfold Rule.Selected at ok
    dsimp only at ok
    split at ok
    next small =>
      have total := (ok.bounds (compiled s p.modes p.body)).2.2
      rw [List.length_drop,Nat.add_sub_cancel' small] at total
      exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq total)
    next => cases ok

variable {S : Type}

def run (ops : Ops S) (p : Rule) (h : Heap S) (i : ObjectId) (s : Text) :=
  if supported p.header s then
    after (get ops.getter h i RegExpExec.lastKey (.object i) ops.fuel) fun v t =>
      after (Strings.toNumber ops.strings t v) fun n u => commit ops p.header s i (p.search s n) u
  else none

def Executed (ops : Ops S) (p : Rule) (h : Heap S) (i : ObjectId) (s : Text)
    (out : Outcome S AnswerId) :=
  supported p.header s = true ∧
    Follows (Get ops.getter h i RegExpExec.lastKey (.object i) ops.fuel) (fun v t =>
      Follows (Strings.Coerced ops.strings t v .number ops.strings.codec.asNumber)
        fun n u result => ∃ r, p.Selected s n r ∧ Committed ops p.header s i r u result) out

variable {ops : Ops S} {h : Heap S} {i : ObjectId}

theorem run_iff : run ops p h i s = some out ↔ Executed ops p h i s out := by
  rw [run,Executed]
  split
  next ok =>
    have small := (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1).2
    rw [and_iff_right ok]
    refine Outcome.after_iff (fun _ => get_iff.symm) fun _ _ =>
      Outcome.after_iff (fun _ => Strings.coerce_iff) fun n u => ?_
    constructor
    · exact fun eq => ⟨_,search_iff.mp rfl,(commit_iff small).mp eq⟩
    · rintro ⟨r,selected,finish⟩
      rw [search_iff.mpr selected]
      exact (commit_iff small).mpr finish
  next no =>
    constructor
    · intro eq;cases eq
    · exact fun hit => False.elim (no hit.1)

theorem unique (a : Executed ops p h i s x) (b : Executed ops p h i s y) :
    x = y := Option.some.inj ((run_iff.mpr a).symm.trans (run_iff.mpr b))

end JsProof.Objects.RegExpContext
