import Test262IntlSegmentFieldsRun
import Test262IntlSegmentIndexCheck
import Test262IntlCanonicalData

/-!
Bind both modes to the complete table. Evaluate option and locale list inputs independently from boundary selection. Quantify over all words, intervals and default-language segmentations, without assuming current ICU data.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSegmentFields
open Values Objects


open Intl.SegmentWalk
open Intl.Options (ascii)
open Intl.Options.Choice (Initialized Input chosen)

open GeneratorMeta (V str)

def modeWord : Granularity → Text
  | .grapheme => ascii "grapheme"
  | .word => ascii "word"
  | .sentence => ascii "sentence"

def settings : Mode → List (Option Granularity)
  | .iteration g => [some g]
  | .queries true => [some .word]
  | .queries false => [none,some .grapheme,some .sentence]

def selected (g : Option Granularity) := (g.map fun v => Input.string (modeWord v)).getD .missing

def Entered (m : Mode) : Prop :=
  IntlCanonical.PassedRow (match m with
    | .iteration _ => .array []
    | .queries _ => .omitted) [] ∧
  ∀ g ∈ settings m, Initialized .granularity (selected g) (modeWord (g.getD .grapheme))

theorem entered (m) : Entered m := by
  refine ⟨IntlCanonical.passed ?_,?_⟩
  · cases m <;> rfl
  · intro g _
    apply chosen
    rcases g with _|g
    · kernel_rfl
    · cases g <;> kernel_rfl

def checkText : V → Bool
  | .primitive (.text s) => good s
  | _ => false

def texts (ss : List Text) := ss.map inputValue

theorem allTexts {ss} (ok : List.all ss good = true) : (texts ss).all checkText = true := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    exact (Bool.and_eq_true _ _).mpr ⟨ok.1,ih ok.2⟩

inductive Checks : List Text → Prop
  | done : Checks []
  | visit {s ss} : Prepared s → Checks ss → Checks (s::ss)

theorem checks {ss} (ok : List.all ss good = true) : Checks ss := by
  induction ss with
  | nil => exact .done
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    exact .visit (prepared ok.1) (ih ok.2)

def extra : List V := [.undef,str "grapheme",str "sentence"]

def Loops (p : Program) : Prop :=
  match p.mode with
  | .iteration _ => Checks p.inputs
  | .queries words =>
    (words = false → IntlSegmentIndex.Visit.Holds extra IntlSegmentIndex.Choice.valid) ∧
    IntlSegmentIndex.Visit.Holds (texts p.inputs) checkText ∧ Checks p.inputs

def verify (p : Program) : Bool :=
  decide (0 < p.inputs.length) && decide (p.inputs.length ≤ Arrays.maxLength) && p.inputs.all good

def Passed (p : Program) : Prop := Entered p.mode ∧ 0 < p.inputs.length ∧ Loops p

theorem verified {p} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at ok
  refine ⟨entered _,ok.1.1,?_⟩
  unfold Loops
  cases p.mode with
  | iteration _ => exact checks ok.2
  | queries _ =>
    refine ⟨fun _ => IntlSegmentIndex.Visit.traversal (by decide) (by kernel_rfl),
      IntlSegmentIndex.Visit.traversal ?_ (allTexts ok.2),checks ok.2⟩
    rw [texts,List.length_map]
    exact ok.1.2

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (done : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified done⟩
end JsProof.Test262.IntlSegmentFields
