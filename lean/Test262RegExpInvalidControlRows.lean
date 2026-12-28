import Test262RegExpInvalidControlStep

/-! The consuming for-of body is evaluated separately for a
single UTF-16 unit and for the final empty-string yield. No modulo
operation or read of str can occur on the empty branch. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpInvalidControl
open Objects
open Values (Text)
open StringScripts (World)
open StringFlags (Realm)
open RegExpGlyph (Frame)
open RegExpContext (Literal Invoked)
open Objects.RegExpContext (Rule)
open Values (Number)
open Strings.Series (Singleton single)
open StringFlags (create)
open RegExpControl (Remainder remainder)

structure Body where
  left : Text
  right : Text
  divisor : Nat
  first : Guard
  inside : List Probe
  outside : List Probe
  deriving Repr, Lean.ToExpr

def inputText : Option Nat → Text
  | none => []
  | some n => [n]

def Body.source (a : Body) (v : Option Nat) := a.left ++ inputText v ++ a.right

def Body.locals (a : Body) (v : Option Nat) : Local :=
  ⟨a.source v,inputText v,inputText (v.map fun n => n % a.divisor)⟩

def Body.commands (a : Body) : Option Nat → List Probe
  | none => a.outside
  | some _ => ⟨.wrapped,a.first⟩ :: (a.inside ++ a.outside)

def row (a : Body) (v : Option Nat) :=
  match compile (a.source v) with
  | none => false
  | some p => probe p.rule (a.locals v) (a.commands v)

def Small (v : Option Nat) : Prop := ∀ n, v = some n → n < 65536

inductive Bound (a : Body) : Option Nat → Local → Prop where
  | empty : (Number.ofNat ([] : Text).length).gt .posZero = false →
      Bound a none ⟨a.left ++ [] ++ a.right,[],[]⟩
  | wrapped : (Number.ofNat [n].length).gt .posZero = true →
      Strings.Point.charCodeAt.answer [n] (ArraySearch.truncate .posZero) =
        .number (.ofNat n) →
      Remainder n a.divisor r → Singleton r →
      Bound a (some n) ⟨a.left ++ [n] ++ a.right,[n],[r]⟩

def Executed (a : Body) (v : Option Nat) (r u : Realm) :=
  ∃ p i t, Constructed false (a.source v) p r i t ∧
    Bound a v (a.locals v) ∧ Calls p.rule i (a.locals v) (a.commands v) t.heap u.heap ∧
    u.scope = t.scope

set_option exponentiation.threshold 4096
theorem bound {a : Body} (d : 0 < a.divisor ∧ a.divisor ≤ 65536) (small : Small v) :
    Bound a v (a.locals v) := by
  cases v with
  | none => exact .empty rfl
  | some n =>
    have rem := remainder (small n rfl) d.1 d.2
    exact .wrapped (Number.natural_gt_zero 1) rfl rem (single (Nat.lt_of_lt_of_le (Nat.mod_lt n d.1) d.2))

theorem executed {a : Body} {r : Realm} (old : Frame r.heap)
    (d : 0 < a.divisor ∧ a.divisor ≤ 65536) (small : Small v)
    (ok : row a v = true) : ∃ u, Executed a v r u ∧ Frame u.heap := by
  unfold row at ok
  split at ok
  next => cases ok
  next p compiled =>
    have ctor := constructed old compiled false
    obtain ⟨t,called,last⟩ := calls ctor.frame ctor.receiver ok
    exact ⟨⟨t,(create r []).2.scope⟩,
      ⟨p,_,_,ctor,bound d small,called,rfl⟩,last⟩

end JsProof.Test262.RegExpInvalidControl
