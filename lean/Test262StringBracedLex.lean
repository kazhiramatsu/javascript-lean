import Test262StringBracedPadding

/-! A generated direct eval may contain only a quoted braced escape.
Keep explicit information about an absent closing brace. For a closed
escape a rejection requires a proof that no code point was spelled. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 3100000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.StringBraced
open Objects
open Values (Text Number Datum)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State getter)
open PrimitiveHome (key)
open Objects.Compound.Power (Engine Inputs ExactAt)
open Assign (indexKey lengthKey)
open StringPointBulk (initial Names installed mathId powId)

structure Fault where
  payload : List Char
  closed : Bool
  deriving Repr, Lean.ToExpr

def visible (c : Char) :=
  decide (32 ≤ c.toNat ∧ c.toNat < 127) && c != '"' && c != '\\' &&
  c != '`' && c != '$' && c != '}'

def Fault.tail (x : Fault) : List Char :=
  '\\' :: 'u' :: '{' :: (x.payload ++ if x.closed then ['}', '"'] else ['"'])

def Fault.invalid (x : Fault) :=
  x.payload.all visible &&
  (if x.closed then (point x.payload).isNone else true) &&
  (Text.quoted '"' x.tail).isNone

def Fault.SyntaxError (x : Fault) :=
  x.payload.all visible = true ∧
  (x.closed = true → ∀ cp, ¬CodePoint x.payload cp) ∧
  Text.quoted '"' x.tail = none

theorem invalid {x : Fault} (ok : x.invalid = true) : Fault.SyntaxError x := by
  obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨safe,failed⟩ := Bool.and_eq_true_iff.mp first
  refine ⟨safe,?_,?_⟩
  · intro closed cp isPoint
    rw [ite_eq_left closed,codePoint_iff.mpr isPoint] at failed
    cases failed
  · cases hit : Text.quoted '"' x.tail with
    | none => rfl
    | some val => rw [hit] at last; cases last

inductive Form where
  | quoted (q : Char) (raw : List Char)
  | template (first : Bool) (digits : List Char) (last : Bool)
  | generated (digits : List Char)
  deriving Repr, Lean.ToExpr

def sizeOK (cs : List Char) := decide (1 + (3 + (width + cs.length + 1)) + 1 ≤ 9007199254740991)

def cooked : Form → Option Text
  | .quoted q cs => do
    let (s,[]) ← Text.quoted q (cs ++ [q]) | none
    return s
  | .template _ ds _ => do return Text.encode (← point ds)
  | .generated ds => if sizeOK ds then do return Text.encode (← point ds) else none

/-- Each optional substitution is a literal empty string. -/
inductive Splice : Bool → Text → Prop where
  | omitted : Splice false []
  | present : Text.Characters '"' ['"'] s [] →
      Strings.toText StringCalls.ops initial (text s) = some (.normal value,initial) →
      Splice true value

theorem empty_splice (a : Bool) : Splice a [] := by
  cases a with
  | false => exact .omitted
  | true => exact .present .close rfl

inductive Cooked (engine : Engine) : Form → Text → Prop where
  | quoted : (q = '\'' ∨ q = '"') → Text.Characters q (cs ++ [q]) s [] →
      Cooked engine (.quoted q cs) s
  | template : Splice a first → CodePoint ds cp → Splice b last →
      Cooked engine (.template a ds b) (first ++ Text.encode cp ++ last)
  | generated : Generated engine ['"'] ['"'] ds cp →
      Cooked engine (.generated ds) (Text.encode cp)

theorem cooked_form (ok : cooked x = some s) (exact : ExactAt engine 2 24) :
    Cooked engine x s := by
  cases x with
  | quoted q cs =>
    rw [cooked] at ok
    obtain ⟨⟨t,tail⟩,read,done⟩ := Assign.bind_some_iff.mp ok
    cases tail with
    | nil =>
      cases done
      obtain ⟨quote,chars⟩ := Text.quoted_iff.mp read
      exact .quoted quote chars
    | cons _ _ => cases done
  | template a ds b =>
    rw [cooked] at ok
    obtain ⟨cp,hit,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    have base := Cooked.template (engine := engine) (empty_splice a)
      (codePoint_iff.mp hit) (empty_splice b)
    exact (List.append_nil (Text.encode cp)) ▸ base
  | generated ds =>
    rw [cooked] at ok
    split at ok
    next small =>
      obtain ⟨cp,hit,done⟩ := Assign.bind_some_iff.mp ok
      cases done
      exact .generated (formed exact (codePoint_iff.mp hit) (of_decide_eq_true small))
    next => cases ok

end JsProof.Test262.StringBraced
