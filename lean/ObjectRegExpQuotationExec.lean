import ObjectRegExpEntry
import ObjectRegExpQuotation

/-! Two non-Unicode matchers agree extensionally at each start
position. This relation implies identical search and observable exec
results on any heap, even when cursor coercion or writes fail. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpQuotation
open Values (Text Number)
open RegExpCore (Code scan commit supported run)

structure Same (p q : Code) : Prop where
  captures : p.captures = q.captures
  global : p.global = q.global
  sticky : p.sticky = q.sticky
  fold : p.fold = q.fold
  matcher : ∀ i s, p.attempt i s = q.attempt i s

variable {p q : Code} {S : Type}

theorem Same.refl (p : Code) : Same p p := ⟨rfl,rfl,rfl,rfl,fun _ _ => rfl⟩

theorem Same.scan (a : Same p q) (i : Nat) (s : Text) :
    RegExpCore.scan p i s = RegExpCore.scan q i s := by
  induction s generalizing i with
  | nil => rw [RegExpCore.scan,RegExpCore.scan,a.matcher]
  | cons u s ih => rw [RegExpCore.scan,RegExpCore.scan,a.matcher,a.sticky,ih]

theorem Same.seek (a : Same p q) (s : Text) (v : Number) :
    p.seek s v = q.seek s v := by
  have pos : p.start v = q.start v := by
    rw [Code.start,Code.start,Code.stateful,Code.stateful,a.global,a.sticky]
  rw [Code.seek,Code.seek,pos]
  dsimp only
  rw [a.scan]

theorem Same.commit (a : Same p q) (ops : RegExpUnit.Ops S) (s : Text) (i r h) :
    RegExpCore.commit ops p s i r h = RegExpCore.commit ops q s i r h := by
  have mode : p.stateful = q.stateful := by rw [Code.stateful,Code.stateful,a.global,a.sticky]
  rw [RegExpCore.commit,RegExpCore.commit,mode,a.captures]

theorem bind_congr {A B : Type} (x : Option (Outcome S A))
    {f g : A → Heap S → Option (Outcome S B)} (same : ∀ a h, f a h = g a h) :
    Outcome.after x f = Outcome.after x g := by
  cases x with
  | none => rfl
  | some pair =>
    cases pair with
    | mk c h => cases c with
      | normal v => exact same v h
      | _ => rfl

theorem Same.execute (a : Same p q) (ops : RegExpUnit.Ops S) (h i s) :
    run ops p h i s = run ops q h i s := by
  have capacity : supported p s = supported q s := by
    rw [supported,supported,a.captures,a.fold]
  rw [run,run,capacity]
  split
  · apply bind_congr
    intro v t
    apply bind_congr
    intro n u
    rw [a.seek,a.commit]
  · rfl

end JsProof.Objects.RegExpQuotation
