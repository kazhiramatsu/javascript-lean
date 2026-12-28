import Test262TemporalStringOptionSyntax
import ObjectTemporalRenderResult

/-!
A successful callback returns an object or a primitive. Only an
object result creates a fresh Temporal instance. Primitive observations
preserve the heap and retain the exact returned UTF-16 or Number value.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalStringOption
open Objects Objects.Temporal Objects.Temporal.CoerceOption
open TemporalInvalid (Realm Site Ready Live Fixture)
open Objects.Temporal.Options (Field ascii)
open TemporalConstruct (Input Literal)
open Values (Number Text)

open TemporalRound (Point Created)
abbrev V := Objects.Value

inductive Output where
  | point (a : Point)
  | text (s : Text)
  | integer (z : Int)

def Output.valid : Output → Bool
  | .point a => a.payload.valid
  | .text s => Strings.allowed s
  | .integer z => Literal.safe (.integer z)

inductive Emitted {S : Type} (r : Realm) (w : World S) : Output → V → World S → Prop where
  | point {p i t} : Created r w p i t → t.internal i = some p.payload →
      Emitted r w (.point p) (.object i) t
  | text {s} : Strings.allowed s = true → Emitted r w (.text s) (.primitive (.text s)) w
  | integer {z} : Literal.Exact (.integer z) → Emitted r w (.integer z)
      (.primitive (.number (.ofInt z))) w

theorem emit {out : Output} {S : Type} (r : Realm) (w : World S) (h : out.valid = true) :
    ∃ x t, Emitted r w out x t ∧ w.extendsHeap t := by
  cases out with
  | point a =>
    obtain ⟨i,t,made,result,ext⟩ := TemporalRound.create (p := a) r w h
    exact ⟨_,_,.point made result.slot,ext⟩
  | text s => exact ⟨_,_,.text h,World.unchanged _⟩
  | integer z => exact ⟨_,_,.integer (Literal.exact_value h),World.unchanged _⟩

def utcOnly (input : Input) : Bool :=
  match input.family,input.args with
  | .zonedDateTime,[.big _,.text zone] => decide (zone = ascii "UTC")
  | .zonedDateTime,[.big _,.text zone,.text cal] =>
    decide (zone = ascii "UTC" ∧ cal = ascii "iso8601")
  | .zonedDateTime,_ => false
  | _,_ => true

def display (input : Input) (f : Field → Option Text) (m : Rounding.Mode)
    (a : Point) (s : Text) :=
  utcOnly input && decide (a.offset = 0) && Strings.allowed s &&
    Render.check f m a.payload s

end JsProof.Test262.TemporalStringOption
