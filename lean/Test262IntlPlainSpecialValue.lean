import Test262IntlPlainNumberInput
import ObjectIntlPlainSpecialNamed
import ObjectIntlPlainSpecialPrimitive

/-!
Numerical and direct conversion are genuinely different paths.
A direct string preserves its decimal digits. An argument coerced by
unary plus first passes through binary64 and a shortest-spelling check.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlPlainSpecial
open Values Objects


open Intl Intl.PlainNumber Intl.PlainSpecial
open IntlPlainNumber (Mathematical numeric original suggest)
set_option exponentiation.threshold 4096

def codec : Strings.Codec := ⟨NumberText.render,fun _ => none,NumericText.toNumber⟩

def ops (t : Text) : Strings.Ops Nat :=
  ⟨codec,body t,0,fun _ _ => none⟩

def hint : Datum → Text
  | .null | .flag false => [48]
  | .flag true => [49]
  | .text s => suggest (s.head? == some 45) (if s.head? = some 45 then s.drop 1 else s)
  | _ => []

def normal (d : Datum) : Option Number := do
  let some (.normal n) := codec.asNumber (.primitive d) | none
  return n

def throughNumber (d : Datum) (n : Number) :=
  if n = .nan then some Named.nan.spelling
  else numeric n (hint d) >>= render english .usual

def direct (d : Datum) (n : Number) : Option Text :=
  match d with
  | .text t => Round.parse t >>= render english .usual
  | _ => throughNumber d n

def checkDatum (d : Datum) : Bool :=
  match normal d with
  | none => false
  | some n =>
    match throughNumber d n with
    | none => false
    | some s => decide (direct d n = some s)

inductive Produced (n : Number) (s : Text) : Prop where
  | nan : n = .nan → namedInvoke state 11 .nan = some s → Produced n s
  | finite {x : Round.Decimal} : Mathematical n x → invoke state 11 x = some s →
      FormatOf english .usual x s → Produced n s

def Direct (d : Datum) (n : Number) (s : Text) : Prop :=
  match d with
  | .text t => ∃ x, Round.Exact t x ∧ invoke state 11 x = some s ∧ FormatOf english .usual x s
  | _ => Produced n s

def Compared (d : Datum) := ∃ n s, codec.asNumber (.primitive d) = some (.normal n) ∧
  Produced n s ∧ Direct d n s

theorem produced {d n s} (ok : throughNumber d n = some s) : Produced n s := by
  unfold throughNumber at ok
  split at ok
  next yes => exact .nan yes ((initialized.invoke _).trans ok)
  next =>
    obtain ⟨x,m,formatted⟩ := Assign.bind_some_iff.mp ok
    exact .finite (original m) ((initialized.on.returns x).trans formatted) (Intl.PlainNumber.formatted formatted)

theorem directOf {d n s} (eq : throughNumber d n = some s)
    (ok : direct d n = some s) : Direct d n s := by
  cases d with
  | text t =>
    obtain ⟨x,m,val⟩ := Assign.bind_some_iff.mp ok
    exact ⟨x,Round.parsed m,(initialized.on.returns x).trans val,formatted val⟩
  | _ => exact produced eq

theorem normalOf {d n} (ok : normal d = some n) :
    codec.asNumber (.primitive d) = some (.normal n) := by
  unfold normal at ok
  split at ok
  next _ run => cases ok; exact run
  next => cases ok

theorem compared {d} (ok : checkDatum d = true) : Compared d := by
  cases got : normal d with
  | none => rw [checkDatum,got] at ok; contradiction
  | some n =>
    cases out : throughNumber d n with
    | none => simp only [checkDatum,got,out] at ok; contradiction
    | some s =>
      simp only [checkDatum,got,out] at ok
      exact ⟨n,s,normalOf got,produced out,directOf out (of_decide_eq_true ok)⟩

end JsProof.Test262.IntlPlainSpecial
