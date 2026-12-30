import Test262ShadowCall

/-!
Two distinct foreign evaluator functions share a receiver. Their realms
supply the function prototype and the abrupt call's TypeError constructor.
The evaluated function body has a third lexical realm.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ShadowOrigin
open JsProof.Values
open GlobalVisibility (ascii)
open ShadowCall (Realm World Val Fn End Completion Call Executor Stable Extends
  transfer Transferred invoke Applies invoke_iff)

inductive Body where
  | empty | global | check | make | constant
  deriving Repr

abbrev F := Fn Body
abbrev W := World (List Realm)

def proto (r : Realm) := ShadowWrap.shell r
def prototype (f : F) := (proto f.realm).prototype

def run : Executor Body (List Realm) := fun _ s r _ b _ args =>
  let w := {s with state:=r::s.state}
  match b, args with
  | .check,[.fn f] => some (.normal (.data (.flag (decide (prototype f = some r)))),w)
  | .empty,_ => some (.normal .undef,w)
  | .global,_ => some (.normal (.opaque .global),w)
  | .make,[] =>
    let (f,t) := w.create r Body.constant
    some (.normal (.fn f),t)
  | .constant,[] => some (.normal (.num 1),w)
  | _,_ => none

theorem stable : Stable run := fun _ _ _ _ _ _ _ _ _ _ h => h

def callee : Realm := 3
def home (second : Bool) : Realm := if second then 2 else 1

def wrapped (owner i : Nat) (b : Body) : F :=
  .wrapped owner (i+1) (.closure callee i b)

theorem materialized (owner i : Nat) (b : Body) (log : List Realm) :
    Transferred owner owner ⟨i+1,log⟩ (.fn (.closure callee i b))
      (.normal (.fn (wrapped owner i b)),⟨i+2,log⟩) ∧
    prototype (wrapped owner i b) = some owner := ⟨.wrapped,rfl⟩

def Empty (owner i : Nat) (log : List Realm) :=
  Applies run 2 ⟨i+4,log⟩ (wrapped owner i .empty) .undef [.num 1,.opaque .global]
    (.thrown owner .typeError,⟨i+4,log⟩)

def Return (owner i : Nat) (log : List Realm) :=
  Applies run 2 ⟨i+4,log⟩ (wrapped owner (i+2) .global) .undef []
    (.thrown owner .typeError,⟨i+4,callee::log⟩)

theorem errors (owner i : Nat) (log : List Realm) :
    Empty owner i log ∧ Return owner i log := ⟨invoke_iff.mp rfl,invoke_iff.mp rfl⟩

theorem checked (x : F) (owner i : Nat) (log : List Realm) :
    Transferred owner callee ⟨i+2,log⟩ (.fn x)
      (.normal (.fn (.wrapped callee (i+2) x)),⟨i+3,log⟩) ∧
    Applies run 2 ⟨i+2,log⟩ (wrapped owner i .check) .undef [.fn x]
      (.normal (.data (.flag true)),⟨i+3,callee::log⟩) :=
  ⟨.wrapped,invoke_iff.mp rfl⟩

def Fresh (owner i : Nat) (log : List Realm) :=
  prototype (wrapped owner i .make) = some owner ∧
    Applies run 2 ⟨i+2,log⟩ (wrapped owner i .make) .undef []
      (.normal (.fn (wrapped owner (i+2) .constant)),⟨i+4,callee::log⟩) ∧
    prototype (wrapped owner (i+2) .constant) = some owner

theorem produced (owner i : Nat) (log : List Realm) :
    Fresh owner i log := ⟨rfl,invoke_iff.mp rfl,rfl⟩

theorem different (a b : Bool) :
    prototype (wrapped (home a) i .make) = prototype (wrapped (home b) j .constant) ↔
      a = b := by
  cases a <;> cases b <;> change (some _ = some _ ↔ _)
  all_goals constructor <;> intro h <;> first | rfl | cases h

theorem constructor_unique (a b : Bool) :
    ShadowEval.constructorId a .typeError = ShadowEval.constructorId b .typeError ↔ a = b := by
  rw [ShadowEval.distinct_errors]
  exact ⟨fun p => p.1,fun h => ⟨h,rfl⟩⟩

end JsProof.Test262.ShadowOrigin
