import ObjectIntlDurationRenderer
import ObjectIntlDurationHarness
import ObjectIntlDurationStandalone

/-!
An agreement certificate compares plans before any localized text is supplied. A separator premise is needed only when numeric display is entered. The exponent premise is needed only when the helper actually builds a decimal string.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Duration.Render
open Values (Text)
open Options (ascii)
open Compound.Power (Engine ExactAt)

structure Locale where
  en : Environment
  chosen : Text
  data : Text → Environment
  consistent : data (ascii "en") = en
  separators : Separators
  power : Engine

def clocked (s : Styles.Slots) (ks : List Axis) :=
  ks.any (fun k => Styles.numeric (setting s k).style)

theorem ordinary {s : Styles.Slots} {ks} (no : clocked s ks = false)
    (a b : Separators) (d : Record) (sign : Bool) :
    Spec.walk a s d sign ks = Spec.walk b s d sign ks := by
  induction ks generalizing sign with
  | nil => rfl
  | cons k ks ih =>
    rw [clocked,List.any_cons,Bool.or_eq_false_iff] at no
    rw [Spec.walk,Spec.walk,no.1]
    dsimp only [Bool.false_eq_true,ite_false]
    rw [ih no.2];rfl

structure Host (ld : Locale) (s shown : Styles.Slots) (d : Record) : Prop where
  selected : ld.chosen = ascii "en"
  time : clocked s Styles.ordered = true → ld.separators = Render.colon
  exponent : Helper.power shown d = true → ExactAt ld.power 10 9

theorem Host.spec {ld : Locale} {s t : Styles.Slots} {d : Record} (ok : Host ld s t d) :
    Spec.build ld.separators s d = Spec.build colon s d := by
  cases h : clocked s Styles.ordered with
  | true => rw [ok.time h]
  | false => rw [Spec.build,Spec.build,ordinary h ld.separators colon]

def check (s : Styles.Slots) (d : Record) :=
  match Helper.read s with
  | none => false
  | some visible => decide (Helper.projected visible d = some (Spec.build colon s d))

structure Agrees (ld : Locale) (s t : Styles.Slots) (d : Record) (p : Plan) : Prop where
  locale : ld.chosen = ascii "en"
  spec : Spec.build ld.separators s d = p
  helper : Helper.evaluate ld.power t d = some p
  ordered : Consumed (buckets ld.en p) (list ld.en p) (Spec.parts ld.en p)
  parts : Spec.parts (ld.data ld.chosen) p = Helper.parts ld.en p
  text : render (Spec.parts (ld.data ld.chosen) p) = join (Helper.parts ld.en p)

def Agreement (s : Styles.Slots) (d : Record) : Prop :=
  ∃ t, Helper.read s = some t ∧ ∀ ld, Host ld s t d → ∃ p, Agrees ld s t d p

theorem agreed {s d} (yes : check s d = true) : Agreement s d := by
  rw [check] at yes
  cases visible : Helper.read s with
  | none => rw [visible] at yes;cases yes
  | some t =>
    rw [visible] at yes
    let p := Spec.build colon s d
    have equal : Helper.projected t d = some p := of_decide_eq_true yes
    refine ⟨t,visible,?_⟩
    intro ld ok
    refine ⟨p,ok.selected,ok.spec,(Helper.matches_engine ok.exponent).trans equal,
      (expansion _ _).1,?_,?_⟩
    · rw [ok.selected,ld.consistent]
      exact (expansion _ _).2
    · rw [ok.selected,ld.consistent,(expansion _ _).2,render_join]

end JsProof.Objects.Intl.Duration.Render
