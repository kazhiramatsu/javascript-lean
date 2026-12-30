import Test262RegExpEvalMathCreate

/-! Read each property using the newly stored binding. A fresh RegExp's
source can have different equivalent spellings. The observed typeof
does not depend on which spelling the engine uses. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpEvalMath
open Objects
open Values (Text Number)
open StringScripts (World State proto)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open StringFlags (Scope prototype)
open Assignments (ascii)
open RegExpConstructor (Ops ready raw zero sourceKey)

open RegExpFlags (Flag)

def scope (f : Text) : Scope := {slots := [(regexpId,f)]}

def slots (f : Text) : RegExpDisplay.Slots :=
  fun id => if id = regexpId then some ⟨pattern,f⟩ else none

def restore (f : Text) (render : RegExpDisplay.Render) :=
  RegExpDisplay.calls prototype displayId (slots f) render (StringFlags.getter (scope f))

def receiver : Lookup := RegExpBirth.lookup name regexpId

theorem reference : receiver.Read after := Lookup.read rfl

theorem flags (f : Text) (bit : Flag) :
    Get (StringFlags.getter (scope f)) after regexpId bit.key (.object regexpId) 3
      (.normal (.primitive (.flag (f.contains bit.unit))),after) := by
  have brand : StringFlags.original (scope f) regexpId = some f := rfl
  apply StringFlags.flag brand
  apply search_iff.mpr
  cases bit <;> rfl

theorem index :
    Get StringScripts.getter after regexpId lastKey (.object regexpId) 3 (.normal zero,after) :=
  get_iff.mpr rfl

def typeOf : Objects.Value → Option Text
  | .primitive (.text _) => some (ascii "string")
  | _ => none

theorem display (f : Text) (render : RegExpDisplay.Render) :
    Get (restore f render) after regexpId sourceKey (.object regexpId) 3
      (.normal (.primitive (.text (render ⟨pattern,f⟩))),after) ∧
    typeOf (.primitive (.text (render ⟨pattern,f⟩))) = some (ascii "string") := by
  have origin : slots f regexpId = some ⟨pattern,f⟩ := rfl
  exact ⟨RegExpDisplay.inherited origin (search_iff.mpr rfl) render _,rfl⟩

inductive Query where
  | flag (field : Flag) (expected : Bool)
  | index (n : Nat)
  | differs (s : Text)
  deriving Repr, Lean.ToExpr

def test (f : Text) : Query → Bool
  | .flag bit answer => decide (f.contains bit.unit = answer)
  | .index n => decide (n = 0)
  | .differs s => decide (ascii "string" ≠ s)

def Read (f : Text) (q : Query) : Prop :=
  receiver.Read after ∧ match q with
  | .flag bit answer =>
    Get (StringFlags.getter (scope f)) after regexpId bit.key (.object regexpId) 3
      (.normal (.primitive (.flag answer)),after)
  | .index n => Get StringScripts.getter after regexpId lastKey (.object regexpId) 3
      (.normal (.primitive (.number (.ofNat n))),after)
  | .differs s => ∀ render, ∃ v t,
      Get (restore f render) after regexpId sourceKey (.object regexpId) 3 (.normal v,after) ∧
      typeOf v = some t ∧ t ≠ s

theorem read {f : Text} {q : Query} (ok : test f q = true) : Read f q := by
  refine ⟨reference,?_⟩
  cases q with
  | flag bit answer =>
    rw [test,decide_eq_true_eq] at ok
    cases ok
    exact flags _ _
  | index n =>
    rw [test,decide_eq_true_eq] at ok
    cases ok
    exact index
  | differs s =>
    rw [test,decide_eq_true_eq] at ok
    exact fun render => ⟨_,_,(display f render).1,(display f render).2,ok⟩

end JsProof.Test262.RegExpEvalMath
