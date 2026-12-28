import Test262TemporalStringOptionSyntax

/-!
Resolve each option from the returned string or its method default.
The assertion is checked against a separately computed result. Paired
operands retain both the construction order and the call direction.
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

open TemporalRound (Point Converted Held Created)
open TemporalTypes (Global TypeErrorInfo)
open TemporalOptions (Clean)
open Rounding (Mode)

variable {p : Program} {a b out : Point} {arg : Option Point} {m : Mode} {u : Text}
  {S : Type} {r : Realm} {e : TypeErrorInfo} {i j : ObjectId} {w t v z : World S}
  {strict : Bool} {s : Sample}

def choose (first : Bool) (a b : Point) : Point := if first then a else b

def compare (x : Input) (m : Mode) (u : Text) (a : Point) : Test → Bool
  | .round view expected =>
    TemporalRound.test a view m ⟨u,expected⟩
  | .pair y first since xs =>
    match TemporalRound.prepare y with
    | none => false
    | some b =>
      decide (a.offset = 0 ∧ b.offset = 0 ∧ x.family = b.payload.family) &&
        TemporalDelta.test since false m (choose first a b) (choose first b a) u xs

def check (p : Program) :=
  p.site.target.admitted && p.plan.valid p.input.family p.bag p.reply &&
  match TemporalRound.prepare p.input, Rounding.readMode p.spelling, p.smallest with
  | some a, some m, some u =>
    decide (p.spelling = ascii m.name) && compare p.input m u a p.test
  | _,_,_ => false

inductive Computes (p : Program) (m : Mode) (u : Text) :
    Point → Option Point → Point → Prop where
  | round {a view expected value} :
      p.test = .round view expected → Converted p.input a →
      TemporalRound.Result a m u value →
      TemporalRound.Observed view value expected →
      Computes p m u a none ⟨value,a.offset⟩
  | pair {a b y first since xs d} :
      p.test = .pair y first since xs →
      Converted p.input a → Converted y b →
      a.offset = 0 → b.offset = 0 → p.input.family = b.payload.family →
      TemporalDelta.Correct since false m (choose first a b) (choose first b a) u xs d →
      Computes p m u (choose first a b) (some (choose first b a)) ⟨.duration d,0⟩

structure Checked (p : Program) (m : Mode) (u : Text) (a : Point)
    (arg : Option Point) (out : Point) : Prop where
  listed : p.site.target.Listed
  order : CoerceOption.Valid p.plan p.input.family p.bag p.reply
  mode : Rounding.readMode p.spelling = some m
  spelling : p.spelling = ascii m.name
  smallest : p.smallest = some u
  evaluation : Computes p m u a arg out

theorem checked (ok : check p = true) :
    ∃ m u a arg out, Checked p m u a arg out := by
  simp only [check,Bool.and_eq_true] at ok
  obtain ⟨⟨admitted,order⟩,go⟩ := ok
  cases init : TemporalRound.prepare p.input <;> rw [init] at go
  · cases go
  cases mode : Rounding.readMode p.spelling <;> rw [mode] at go
  · cases go
  cases unit : p.smallest <;> rw [unit] at go
  · cases go
  obtain ⟨spell,test⟩ := Bool.and_eq_true_iff.mp go
  have h := TemporalRound.converted init
  have field := CoerceOption.valid order
  have named := of_decide_eq_true spell
  have listed := TemporalBuiltin.listed admitted
  cases shape : p.test with
  | round view expected =>
    rw [shape,compare] at test
    obtain ⟨_,compute,assertion⟩ := TemporalRound.tested test
    exact ⟨_,_,_,_,_,listed,field,mode,named,unit,.round shape h compute assertion⟩
  | pair y first since xs =>
    rw [shape,compare] at test
    cases second : TemporalRound.prepare y <;> rw [second] at test
    · cases test
    obtain ⟨same,test⟩ := Bool.and_eq_true_iff.mp test
    obtain ⟨az,bz,fam⟩ := of_decide_eq_true same
    obtain ⟨_,correct⟩ := TemporalDelta.correct test
    exact ⟨_,_,_,_,_,listed,field,mode,named,unit,
      .pair shape h (TemporalRound.converted second) az bz fam correct⟩

theorem Computes.valid (h : Computes p m u a arg out) : out.payload.valid = true := by
  cases h with
  | round _ _ result _ => exact result.valid
  | pair _ _ _ _ _ _ result => exact result.valid

end JsProof.Test262.TemporalStringOption
