import Test262ShadowCallMachine

/-!
Call examples with exact entry logs. Non-callable arguments fail before
entry. Non-callable returns and exceptions fail after entry. A caller
callback returning across both boundaries sees the original lexical realm.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ShadowCall
open JsProof.Values
open GlobalVisibility (ascii)

inductive Code where
  | constant (x : Datum)
  | ret (v : Opaque)
  | assigned (x : Datum)
  | secret (s : Text)
  | raise
  | attempt (caught ordinary : Text)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Memo where
  log : List Realm := []
  argumentsValue : Option Datum := none
  deriving Repr, DecidableEq

def Memo.enter (s : Memo) (r : Realm) := {s with log := r::s.log}
abbrev F := Fn Code
abbrev V := Val Code
abbrev W := World Memo

def readSecret : F → Datum
  | .closure _ _ (.secret s) => .text s
  | _ => .undef

theorem hidden (r i : Nat) (f : F) : readSecret (.wrapped r i f) = .undef := rfl

/-- The branch using Error.prototype.toString is intentionally outside
the profile. The proof must reach the native TypeError branch. -/
def caughtResult (r : Realm) (caught ordinary : Text) : End Memo V → Option (End Memo V)
  | (.normal _,s) => some (.normal (.data (.text ordinary)),s)
  | (.thrown u .typeError,s) =>
    if r = u then some (.normal (.data (.text caught)),s) else none
  | (.thrown _ .error,_) => none

def callback (k : Call Code Memo) (s : W) (r : Realm) (caught ordinary : Text) :
    List V → Option (End Memo V)
  | [.fn f] => (k s f .undef []).bind (caughtResult r caught ordinary)
  | _ => none

def run : Executor Code Memo := fun k w r i c _ xs =>
  let s := {w with state := w.state.enter r}
  match c with
  | .constant x => some (.normal (.data x),s)
  | .ret tag => some (.normal (.opaque tag),s)
  | .assigned x =>
    let next := {s.state with argumentsValue := some x}
    some (.normal (.data (next.argumentsValue.getD .undef)),{s with state:=next})
  | .secret x => some (.normal (.data (readSecret (.closure r i (.secret x)))),s)
  | .raise => some (.thrown r .error,s)
  | .attempt t u => callback k s r t u xs

theorem callback_stable (more : Extends k j)
    (ok : callback k s r a b xs = some out) : callback j s r a b xs = some out := by
  cases xs with
  | nil => cases ok
  | cons x xs =>
    cases xs with
    | cons => cases x <;> cases ok
    | nil =>
      cases x with
      | fn f =>
        change (k s f .undef []).bind _ = some out at ok
        change (j s f .undef []).bind _ = some out
        cases e : k s f .undef [] with
        | none => rw [e] at ok;cases ok
        | some p => rw [e] at ok;rw [more _ _ _ _ _ e];exact ok
      | _ => cases ok

theorem run_stable : Stable run := by
  intro k j more w r i c self args out h
  cases c with
  | attempt => exact callback_stable more h
  | _ => exact h

def initial : W := ⟨0,{}⟩
def inner (c : Code) : F := .closure 1 0 c
def exposed (c : Code) : F := .wrapped 0 1 (inner c)
def created : W := initial.fresh.fresh

theorem exposed_iff (c : Code) (f : F) (w : W) :
    Transferred 0 0 initial.fresh (.fn (inner c)) (.normal (.fn f),w) ↔
      f = exposed c ∧ w = created := by
  constructor
  · intro h;cases h;exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩;exact .wrapped

theorem rejected_argument (t : Opaque) (c : Code) (n : Nat) :
    Applies run (n+1) created (exposed c) .undef [.num 1,.opaque t] (.thrown 0 .typeError,created) :=
  invoke_iff.mp rfl

theorem rejected_return (t : Opaque) (n : Nat) :
    Applies run (n+2) created (exposed (.ret t)) .undef []
      (.thrown 0 .typeError,⟨2,⟨[1],none⟩⟩) :=
  invoke_iff.mp rfl

theorem thrown_return (n : Nat) : Applies run (n+2) created (exposed .raise) .undef []
    (.thrown 0 .typeError,⟨2,⟨[1],none⟩⟩) :=
  invoke_iff.mp rfl

theorem local_catch (a b : Text) (n : Nat) :
    Applies run (n+4) created.fresh (exposed (.attempt a b)) .undef [.fn (.closure 0 2 .raise)]
      (.normal (.data (.text a)),⟨4,⟨[0,1],none⟩⟩) :=
  invoke_iff.mp rfl

theorem transparent (d : Datum) (n : Nat) :
    let target := Fn.proxy 1 (inner (.constant d))
    let wrapper := Fn.wrapped 0 2 target
    Transferred 0 0 created (.fn target) (.normal (.fn wrapper),created.fresh) ∧
    Applies run (n+3) created.fresh wrapper .undef []
      (.normal (.data d),⟨3,⟨[1],none⟩⟩) ∧
    Applies run (n+4) ⟨4,⟨[1],none⟩⟩ (.proxy 3 wrapper) .undef []
      (.normal (.data d),⟨4,⟨[1,1],none⟩⟩) :=
  ⟨.wrapped,invoke_iff.mp rfl,invoke_iff.mp rfl⟩

theorem read_inner (x : Text) (n : Nat) :
    Applies run (n+2) created (exposed (.secret x)) .undef []
      (.normal (.data (.text x)),⟨2,⟨[1],none⟩⟩) :=
  invoke_iff.mp rfl

end JsProof.Test262.ShadowCall
