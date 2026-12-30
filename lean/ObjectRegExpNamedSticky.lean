import ObjectRegExpNamedDispatch

/-! Case-sensitive code-unit RegExpBuiltinExec for a sticky RegExp
with named captures. The sticky code is used only for selection. The
existing stateful publication branch writes lastIndex before allocating
the match array and the null-prototype group dictionary. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpNamedSticky
open RegExpNames (Built)
open RegExpCore (Code Hit last AnswerId Written)
open RegExpUnit (Ops)
open Outcome (after Follows)
open Values (Text Number)

def code (p : RegExpNames.Program) : Code := {p.code with sticky := true}

theorem at_requested (ok : (code p).Selected s n (some a)) :
    a.start.index = (code p).start n := by
  unfold RegExpCore.Code.Selected at ok
  dsimp only at ok
  split at ok
  next => exact ok.sticky_start rfl
  next => cases ok

variable {S : Type} {ops : Ops S} {p : RegExpNames.Program} {s : Text} {h : Heap S}
  {i : ObjectId} {n : Number} {out : Outcome S AnswerId}

def commit (ops : Ops S) (p : RegExpNames.Program) (s : Text) (i : ObjectId) (r : Option Hit) (h : Heap S) :=
  RegExpNames.publish ops {p with global := true} s i r h

def Committed (ops : Ops S) (p : RegExpNames.Program) (s : Text) (i : ObjectId) (r : Option Hit) (h : Heap S) :=
  Follows (Written ops i (last r) h) (fun ok t result =>
    if ok then Built ops.arrayPrototype s p.names t r result else
      (Completion.typeError,t) = result)

theorem commit_iff (small : p.names.length < Arrays.maxLength) :
    commit ops p s i r h = some out ↔ Committed ops p s i r h out :=
  RegExpNames.publish_iff (p := {p with global := true}) small

def search (ops : Ops S) (p : RegExpNames.Program) (s : Text) (i : ObjectId) (n : Number) (h : Heap S) :=
  commit ops p s i ((code p).seek s n) h

def Searched (ops : Ops S) (p : RegExpNames.Program) (s : Text) (i : ObjectId) (n : Number) (h : Heap S)
    (out : Outcome S AnswerId) :=
  ∃ r, (code p).Selected s n r ∧ Committed ops p s i r h out

theorem search_iff (small : p.names.length < Arrays.maxLength) :
    search ops p s i n h = some out ↔ Searched ops p s i n h out := by
  constructor
  · intro ok
    exact ⟨_,RegExpCore.seek_iff.mp rfl,(commit_iff small).mp ok⟩
  · rintro ⟨_,chosen,done⟩
    rw [search,RegExpCore.seek_iff.mpr chosen]
    exact (commit_iff small).mpr done

def allowed (p : RegExpNames.Program) (s : Text) :=
  !p.unicode && RegExpUnicode.allowed (code p) s

def run (ops : Ops S) (p : RegExpNames.Program) (h : Heap S) (i : ObjectId) (s : Text) :=
  if allowed p s then
    after (get ops.getter h i RegExpExec.lastKey (.object i) ops.fuel) fun v t =>
      after (Strings.toNumber ops.strings t v) (search ops p s i)
  else none

def Executed (ops : Ops S) (p : RegExpNames.Program) (h : Heap S) (i : ObjectId) (s : Text) :=
  fun out => allowed p s = true ∧
    Follows (Get ops.getter h i RegExpExec.lastKey (.object i) ops.fuel) (fun v t =>
      Follows (Strings.Coerced ops.strings t v .number ops.strings.codec.asNumber)
        (Searched ops p s i)) out

theorem run_iff : run ops p h i s = some out ↔ Executed ops p h i s out := by
  rw [run,Executed]
  split
  next ok =>
    have valid := (Bool.and_eq_true_iff.mp ok).2
    have small : p.names.length < Arrays.maxLength :=
      (of_decide_eq_true (Bool.and_eq_true_iff.mp valid).2).2.1
    rw [and_iff_right ok]
    exact Outcome.after_iff (fun _ => get_iff.symm) fun _ _ =>
      Outcome.after_iff (fun _ => Strings.coerce_iff) fun _ _ => search_iff small
  next no =>
    constructor
    · intro eq;cases eq
    · intro hit;exact False.elim (no hit.1)

end JsProof.Objects.RegExpNamedSticky
