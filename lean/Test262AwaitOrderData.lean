import Test262AwaitReactionResolve
import Test262TypedLocaleResizeDigits
import Test262RestCaptureReadList
import Test262Reflexivity

/-!
Event specification independent of the reaction driver. Decimal text is verified against NumberText. The final array comparison uses two separately allocated dense arrays and length plus indexed Get for both.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AwaitOrder
open JsProof.Objects
open JsProof.Values (Datum Number Text)
open GeneratorMeta (V key num)
open Async (unitResult)
open AsyncEdge (World bind_some guard_true)
open AwaitReaction (numeric receiver resolve suspend dispatch)
open AwaitReaction.Deferred (Batch Driver Execution)

inductive Event where
  | callThen
  | resume
  | other
  | verify
  | done
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Mode where
  | patched (value : Nat) (prefixText : Text)
  | counter (first : Text) (rest : List Text)
  | synchronous (value : Nat) (prefixText : Text)
  deriving Repr, DecidableEq, Lean.ToExpr

def Mode.valueOf : Mode → Option Nat
  | .patched v _ | .synchronous v _ => some v
  | _ => none

def Mode.calls : Mode → Nat
  | .counter _ rest => rest.length+1
  | _ => 0

def Mode.request : Mode → AwaitReaction.Operand
  | .patched v _ => .native (.fulfilled (numeric v))
  | .counter .. => .ordinary (.callable .increment)
  | .synchronous .. => .direct .undef

def Mode.labels : Mode → List Text
  | .patched _ label => [label]
  | .counter head rest => head::rest
  | .synchronous .. => []

/-- The paired script registers one independent reaction per resume and one more between consecutive thenable suspensions. -/
def weave : List Text → List Event
  | [] => [.callThen,.other,.resume]
  | _::tail => [.callThen,.other,.resume,.other] ++ weave tail

def Mode.events (m : Mode) :=
  (match m with
   | .counter _ tail => weave tail
   | _ => [.resume,.other]) ++ [.verify,.done]

theorem blocks (ys : List Text) :
    (weave ys).length = 4 * ys.length + 3 := by
  induction ys with
  | nil => rfl
  | cons _ ys ih =>
    rw [weave,List.length_append,ih]
    change 4 + (4 * ys.length + 3) = 4 * ys.length.succ + 3
    rw [Nat.mul_succ]
    rw [← Nat.add_assoc,Nat.add_comm 4 _]

def Mode.capacity : Mode → Nat
  | .counter _ rest => 2*rest.length + 1
  | _ => 1

inductive Item where
  | literal (text : Text)
  | plusValue (prefixText : Text)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Program where
  mode : Mode
  wanted : List Item
  count : Option Nat
  firstPromise : Text
  reactions : List Text
  deriving Repr, DecidableEq, Lean.ToExpr

def digits (n : Nat) : Text :=
  if n < 11 then TypedLocaleResize.decimal n
  else NumberText.digits n

theorem forty_two : NumberText.render (.ofNat 42) = some (digits 42) := by kernel_rfl

/-- The small-counter fast path uses the ordinary decimal certificate for every digit. -/
def spells (n : Nat) : Bool :=
  if n < 11 then true
  else if n = 42 then true
  else decide (NumberText.render (.ofNat n) = some (digits n))

theorem decimal (n : Nat) (ok : spells n = true) :
    NumberText.render (.ofNat n) = some (digits n) := by
  by_cases small : n < 11
  · rw [digits,ite_eq_left small];exact TypedLocaleResize.digits n small
  by_cases same : n = 42
  · cases same;exact forty_two
  rw [spells,ite_eq_right small,ite_eq_right same] at ok
  exact of_decide_eq_true ok

def encode (s : Text) (n : Nat) : Option Text := do
  guard (n ≤ 999999)
  guard (spells n)
  pure (s ++ digits n)

theorem encoded (h : encode s n = some t) :
    ∃ suffix, NumberText.render (.ofNat n) = some suffix ∧ t = s ++ suffix := by
  unfold encode at h
  obtain ⟨_,_,h⟩ := bind_some h
  obtain ⟨_,yes,h⟩ := bind_some h
  cases h
  exact ⟨_,decimal n (guard_true yes),rfl⟩

def Item.render (m : Mode) : Item → Option Text
  | .literal t => some t
  | .plusValue s => do encode s (← m.valueOf)

def expected (m : Mode) : List Item → Option (List Text)
  | [] => some []
  | t::ts => do pure ((← t.render m)::(← expected m ts))

def strings : List Text → List V := List.map (fun x => .primitive (.text x))

def Compared (actual wanted : List Text) :=
  let h := RestArguments.initial
  RestCapture.Compared (RestArguments.packed h (strings actual)) h.nodes.length
    (strings actual) (strings wanted)

theorem arrays {actual wanted : List Text}
    (ok : actual = wanted) (small : actual.length ≤ Arrays.maxLength) : Compared actual wanted := by
  have len : (strings actual).length ≤ Arrays.maxLength := by
    rw [strings,List.length_map]; exact small
  exact RestCapture.compared (RestArguments.allocate _ len).2.1 len (congrArg strings ok)

end JsProof.Test262.AwaitOrder
