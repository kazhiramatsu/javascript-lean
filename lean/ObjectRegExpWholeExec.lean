import ObjectRegExpWhole
import ObjectRegExpFoldSpan

/-! Executable shortcut for an anchored class. Preserve Get,
ToNumber and Commit in both code-unit and code-point modes. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpWhole
open Values (Text Number)
open RegExpCore (Class AnswerId commit)
open RegExpUnit (Ops)
open RegExpUnicode (points locate)
open Strings.Iteration (split)
open Outcome (after)

theorem units (p : Class) (s : Text) (n : Number) :
    (code p).seek s n = result p s := by
  rw [RegExpCore.Code.seek]
  change (if 0 ≤ s.length then RegExpCore.scan (code p) 0 (s.drop 0) else none) = _
  rw [ite_eq_left (Nat.zero_le _),List.drop_zero,exact_scan]

def translated (book : RegExpUnicode.Edition) (p : Class) (s : Text) :=
  let segments := split s
  (result p (points segments)).map (RegExpUnicode.result book s segments 0)

theorem points_selected (book : RegExpUnicode.Edition) (p : Class) (s : Text) (n : Number) :
    RegExpUnicode.search book (code p) s n = translated book p s := by
  unfold RegExpUnicode.search translated
  rw [show (code p).start n = 0 by rfl,ite_eq_left (Nat.zero_le _)]
  dsimp only
  rw [RegExpRunPlus.zero,List.drop_zero,exact_scan]

variable {S A B : Type}

theorem bind_eq {x : Option (Outcome S A)} {f g : A → Heap S → Option (Outcome S B)}
    (eq : ∀ a h, f a h = g a h) : after x f = after x g := by
  cases x with
  | none => rfl
  | some x =>
    obtain ⟨c,t⟩ := x
    cases c with
    | normal a => exact eq a t
    | _ => rfl

def finishMatch (ops : Ops S) (p : Class) (u : Bool) (i : ObjectId) (s : Text)
    (h : Heap S) : Option (Outcome S AnswerId) :=
  if u then
    let r := translated .ecma2025 p s
    if RegExpUnicode.forward r then commit ops (code p) s i r h else none
  else commit ops (code p) s i (result p s) h

def allowed (p : Class) (u : Bool) (s : Text) :=
  if u then RegExpUnicode.allowed (code p) s else RegExpCore.supported (code p) s

def execute (ops : Ops S) (p : Class) (u : Bool) (h : Heap S) (i : ObjectId) (s : Text) :=
  if allowed p u s then
    after (get ops.getter h i RegExpExec.lastKey (.object i) ops.fuel) fun v t =>
      after (Strings.toNumber ops.strings t v) fun _ => finishMatch ops p u i s
  else none

theorem unit_exec (ops : Ops S) (p : Class) (h : Heap S) (i : ObjectId) (s : Text) :
    execute ops p false h i s = RegExpCore.run ops (code p) h i s := by
  rw [execute,RegExpCore.run,show allowed p false s = RegExpCore.supported (code p) s by rfl]
  split
  · apply bind_eq
    intro v t
    apply bind_eq
    intro n y
    rw [units]
    rfl
  · rfl

theorem point_exec (ops : Ops S) (p : Class) (h : Heap S) (i : ObjectId) (s : Text) :
    execute ops p true h i s = RegExpUnicode.run .ecma2025 ops (code p) h i s := by
  rw [execute,RegExpUnicode.run,show allowed p true s = RegExpUnicode.allowed (code p) s by rfl]
  split
  · apply bind_eq
    intro v t
    apply bind_eq
    intro n y
    unfold RegExpUnicode.publish
    rw [points_selected]
    rfl
  · rfl

end JsProof.Objects.RegExpWhole
