import Test262TemporalStringOptionDelta
import Test262TemporalStringOptionPatch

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

variable {p : Program} {a b : Point} {out : Output} {arg : Option Point} {m : Mode} {u : Text}
  {S : Type} {r : Realm} {e : TypeErrorInfo} {i j : ObjectId} {w t v z : World S}
  {strict : Bool} {s : Sample}

def choose (first : Bool) (a b : Point) : Point := if first then a else b

def compare (p : Program) (m : Mode) (u : Text) (a : Point) : Test → Bool
  | .change extra exp => change p a extra exp
  | .add y sub exp =>
    (TemporalRound.prepare y).any (fun b => add p a b sub exp)
  | .display s => display p.input (p.bag.lookup p.reply) m a s
  | .period xs => period p.bag.field m u a xs
  | .total z => total a u z
  | .round view expected =>
    TemporalRound.test a view m ⟨u,expected⟩
  | .pair y first since xs =>
    match TemporalRound.prepare y with
    | none => false
    | some b =>
      decide (a.offset = 0 ∧ b.offset = 0 ∧ p.input.family = b.payload.family) &&
        delta p.bag.field since m (choose first a b) (choose first b a) u xs

def check (p : Program) :=
  p.site.target.admitted && p.plan.valid p.input.family p.bag p.reply &&
  match TemporalRound.prepare p.input, Rounding.readMode p.spelling, p.unitValue with
  | some a, some m, some u =>
    decide (p.spelling = ascii m.name) && compare p m u a p.test
  | _,_,_ => false

inductive Computes (p : Program) (m : Mode) (u : Text) :
    Point → Option Point → Output → Prop where
  | change {a extra exp value} : p.test = .change extra exp →
      Converted p.input a → Changed p a extra exp value →
      Computes p m u a none (.point ⟨value,0⟩)
  | add {a b y sub exp value} : p.test = .add y sub exp →
      Converted p.input a → Converted y b → Addition p a b sub exp value →
      Computes p m u a (some b) (.point ⟨value,0⟩)
  | display {a s : _} : p.test = .display s → Converted p.input a →
      utcOnly p.input = true → a.offset = 0 → Strings.allowed s = true →
      Render.TextResult (p.bag.lookup p.reply) m a.payload s →
      Computes p m u a none (.text s)
  | period {a xs d} : p.test = .period xs → Converted p.input a →
      Period p.bag.field m u a xs d → d.valid = true →
      Computes p m u a none (.point ⟨.duration d,0⟩)
  | total {a z : _} : p.test = .total z → Converted p.input a → Total a u z →
      Computes p m u a none (.integer z)
  | round {a view expected value} :
      p.test = .round view expected → Converted p.input a →
      TemporalRound.Result a m u value →
      TemporalRound.Observed view value expected →
      Computes p m u a none (.point ⟨value,a.offset⟩)
  | pair {a b y first since xs d} :
      p.test = .pair y first since xs →
      Converted p.input a → Converted y b →
      a.offset = 0 → b.offset = 0 → p.input.family = b.payload.family →
      Difference p.bag.field since m (choose first a b) (choose first b a) u xs d →
      Computes p m u (choose first a b) (some (choose first b a)) (.point ⟨.duration d,0⟩)

structure Checked (p : Program) (m : Mode) (u : Text) (a : Point)
    (arg : Option Point) (out : Output) : Prop where
  listed : p.site.target.Listed
  order : CoerceOption.Valid p.plan p.input.family p.bag p.reply
  mode : Rounding.readMode p.spelling = some m
  spelling : p.spelling = ascii m.name
  unit : p.unitValue = some u
  evaluation : Computes p m u a arg out

theorem checked (ok : check p = true) :
    ∃ m u a arg out, Checked p m u a arg out := by
  simp only [check,Bool.and_eq_true] at ok
  obtain ⟨⟨admitted,order⟩,go⟩ := ok
  cases init : TemporalRound.prepare p.input <;> rw [init] at go
  · cases go
  cases mode : Rounding.readMode p.spelling <;> rw [mode] at go
  · cases go
  cases unit : p.unitValue <;> rw [unit] at go
  · cases go
  obtain ⟨spell,test⟩ := Bool.and_eq_true_iff.mp go
  have h := TemporalRound.converted init
  have field := CoerceOption.valid order
  have named := of_decide_eq_true spell
  have listed := TemporalBuiltin.listed admitted
  cases shape : p.test with
  | change extra exp =>
    rw [shape,compare] at test
    obtain ⟨_,result⟩ := changed test
    exact ⟨_,_,_,_,_,listed,field,mode,named,unit,.change shape h result⟩
  | add y sub exp =>
    rw [shape,compare] at test
    cases second : TemporalRound.prepare y <;> rw [second] at test
    · cases test
    obtain ⟨_,result⟩ := added test
    exact ⟨_,_,_,_,_,listed,field,mode,named,unit,
      .add shape h (TemporalRound.converted second) result⟩
  | display s =>
    rw [shape,compare,display] at test
    simp only [Bool.and_eq_true,decide_eq_true_eq] at test
    obtain ⟨⟨⟨iso,off⟩,safe⟩,printed⟩ := test
    exact ⟨_,_,_,_,_,listed,field,mode,named,unit,.display shape h iso off safe (Render.checked printed)⟩
  | period xs =>
    rw [shape,compare] at test
    obtain ⟨_,observed,safe⟩ := periodResult test
    exact ⟨_,_,_,_,_,listed,field,mode,named,unit,.period shape h observed safe⟩
  | total z =>
    rw [shape,compare] at test
    exact ⟨_,_,_,_,_,listed,field,mode,named,unit,.total shape h (totalResult test)⟩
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
    obtain ⟨_,correct⟩ := differs test
    exact ⟨_,_,_,_,_,listed,field,mode,named,unit,
      .pair shape h (TemporalRound.converted second) az bz fam correct⟩

theorem Computes.valid (h : Computes p m u a arg out) : out.valid = true := by
  cases h with
  | change _ _ h => exact h.valid
  | add _ _ _ h => exact h.valid
  | display _ _ _ _ ok _ => exact ok
  | period _ _ _ ok => exact ok
  | total _ _ h => exact h.exact
  | round _ _ result _ => exact result.valid
  | pair _ _ _ _ _ _ result => exact result.valid

theorem Computes.admits (h : Computes p m u a arg out) : p.test.admits p.input.family := by
  cases h with
  | change shape init result => rw [shape]; exact result.admits init.family
  | add shape | pair shape | round shape | display shape | period shape | total shape =>
    rw [shape]
    exact True.intro

end JsProof.Test262.TemporalStringOption
