import Test262OperatorEvalStore

/-!
The operator consumes the actual input value. On primitive inputs the addition primitives are unchanged. Both ToString calls are observed. Numeric conversion occurs once for unary plus and again inside global isNaN.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.OperatorEval
open JsProof.Values (Text Number Datum)
open JsProof.Objects
open JsProof.Objects.Strings
open StringScripts (World getter proto)
open StringEvalVar (Argument Permission evaluate Input Created)
open StringCreation (realm)
open Assignments (ascii)
open PrimitiveHome (key)

abbrev V := Objects.Value

def apply (m : Method) (h : World) (v : V) : Option (V × World) := do
  match m with
  | .append =>
    let (.normal a,t) ← toText realm.ops h v | none
    let (.normal b,u) ← toText realm.ops t (.primitive (.text [])) | none
    pure (.primitive (.text (a ++ b)),u)
  | .logical => pure (.primitive (.flag (!Properties.truthy v)),h)
  | .plus =>
    let (.normal n,t) ← toNumber realm.ops h v | none
    let (.normal x,u) ← toNumber realm.ops t (.primitive (.number n)) | none
    pure (.primitive (.flag (NumberOps.isNaN (.number x))),u)

def Method.answer : Method → V
  | .append => .primitive (.text (ascii "undefined"))
  | .logical | .plus => .primitive (.flag true)

inductive Converted (h : World) : Method → V → World → Prop where
  | append :
      Coerced realm.ops h .undef .string realm.ops.codec.asText (.normal a,t) →
      Coerced realm.ops t (.primitive (.text [])) .string realm.ops.codec.asText (.normal b,u) →
      Converted h .append (.primitive (.text (a ++ b))) u
  | logical : Converted h .logical (.primitive (.flag (!Properties.truthy .undef))) h
  | plus :
      Coerced realm.ops h .undef .number realm.ops.codec.asNumber (.normal n,t) →
      Coerced realm.ops t (.primitive (.number n)) .number realm.ops.codec.asNumber (.normal x,u) →
      Converted h .plus (.primitive (.flag (NumberOps.isNaN (.number x)))) u

theorem computed (h : World) (m : Method) :
    apply m h .undef = some (m.answer,h) ∧ Converted h m m.answer h := by
  cases m
  · exact ⟨rfl,.append (a := ascii "undefined") (b := []) (t := h)
      (coerce_iff.mp rfl) (coerce_iff.mp rfl)⟩
  · exact ⟨rfl,.logical⟩
  · exact ⟨rfl,.plus (n := .nan) (x := .nan) (t := h)
      (coerce_iff.mp (undefined_number ..)) (coerce_iff.mp rfl)⟩

structure Check where
  method : Method
  expected : V
  deriving Repr, Lean.ToExpr

structure Program where
  binding : Check
  discard : Check
  code : Text
  script : Check
  deriving Repr, Lean.ToExpr

def step (allow : Permission) (strict : Bool) (h : World) (a : Argument) (c : Check) :
    Option World := do
  let t ← prepare c.method h
  let (v,u) ← evaluate allow strict a t
  let (actual,w) ← apply c.method u v
  guard (actual = c.expected)
  pure w

def execute (allow : Permission) (strict : Bool) (p : Program) : Option World := do
  guard (p.code = source)
  let h ← step allow strict initial .binding p.binding
  let t ← step allow strict h .discard p.discard
  step allow strict t (.script p.code) p.script

def Observed (strict : Bool) (h : World) (a : Argument) (c : Check) (w : World) :=
  ∃ t u, Prepared h c.method t ∧ Input strict t a u ∧
    Converted u c.method c.expected w ∧ c.method.answer = c.expected

def Runs (strict : Bool) (p : Program) : Prop :=
  p.code = source ∧ Observed strict initial .binding p.binding initial ∧
  Observed strict initial .discard p.discard initial ∧
  Observed strict initial (.script p.code) p.script (final strict)

end JsProof.Test262.OperatorEval
