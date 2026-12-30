import Test262TemporalInvalidArray
import ObjectTemporalRenderISO

/-!
Accept a constructor or the pure BigInt epoch helper. The expected
spelling must be the forward ISO rendering and must parse back to
the visible fields. The division in the helper truncates toward zero.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalJsonRender
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Ready text)
open IntrinsicOwn (Reads)
open Assign (lengthKey)
open TemporalLex (Reader take word string endTest)

inductive Method where
  | json | display
  deriving Lean.ToExpr, DecidableEq

def Method.name : Method → String
  | .json => "toJSON"
  | .display => "toString"

inductive Source where
  | direct (input : Input)
  | epoch (zoned : Bool) (year average : Int)
  deriving Lean.ToExpr

def stamp (year average : Int) : Int := (year - 1970) * average + average.tdiv 2

def Source.args : Source → Input
  | .direct input => input
  | .epoch false y a => ⟨.instant,[.big (stamp y a)]⟩
  | .epoch true y a => ⟨.zonedDateTime,[.big (stamp y a),.text (ascii "UTC")]⟩

def Source.safe : Source → Bool
  | .direct _ => true
  | .epoch _ _ a => decide (0 < a)

inductive Applied : Source → Input → Prop where
  | direct {input} : Applied (.direct input) input
  | instant {a y n} : 0 < a → n = (y - 1970) * a + a.tdiv 2 →
      Applied (.epoch false y a) ⟨.instant,[.big n]⟩
  | zoned {a y n} : 0 < a → n = (y - 1970) * a + a.tdiv 2 →
      Applied (.epoch true y a) ⟨.zonedDateTime,[.big n,.text (ascii "UTC")]⟩

theorem applied {s : Source} (safe : s.safe = true) : Applied s s.args := by
  cases s with
  | direct _ => exact .direct
  | epoch zoned y a =>
    have pos : 0 < a := of_decide_eq_true safe
    have eq : stamp y a = (y - 1970) * a + a.tdiv 2 := rfl
    cases zoned
    · exact .instant pos eq
    · exact .zoned pos eq

structure Row where
  source : Source
  expected : Text
  deriving Lean.ToExpr

structure Program where
  family : Family
  method : Method
  table : Bool
  rows : List Row
  deriving Lean.ToExpr

variable {S : Type} {r : Realm} {w t u : World S} {f : Family} {m : Method}
  {i a : ObjectId} {x : Row} {xs : List Row} {p : Program}

def Row.check (f : Family) (x : Row) :=
  (x.source.safe && decide (x.source.args.family = f)) &&
    x.source.args.evaluate.any (fun v => Render.checkISO .auto v x.expected)

def check (p : Program) : Bool :=
  decide (p.rows.length ≤ Arrays.maxLength ∧ (p.table = true → p.method = .json)) &&
    p.rows.all (Row.check p.family)

structure Good (f : Family) (x : Row) (v : Payload) : Prop where
  expression : Applied x.source x.source.args
  arguments : x.source.args.Valid v
  family : v.family = f
  output : Render.Encoded .auto v x.expected

theorem checked (h : Row.check f x = true) : ∃ v, Good f x v := by
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨safe,tag⟩ := Bool.and_eq_true_iff.mp left
  cases made : x.source.args.evaluate with
  | none => rw [made] at right; cases right
  | some v =>
    rw [made] at right
    have valid := TemporalConstruct.valid made
    exact ⟨v,applied safe,valid,valid.2.2.1.trans (of_decide_eq_true tag),Render.checkedISO right⟩

end JsProof.Test262.TemporalJsonRender
