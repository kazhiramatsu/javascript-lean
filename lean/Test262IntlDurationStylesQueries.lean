import Test262IntlDurationStylesReturn
import Test262IntlDurationStylesProgram

/-!
An absent fractionalDigits property and an own property reading undefined are different. The checks below require absence in the first case and use the inherited Get result only after that check.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationStyles
open Values Objects


open Intl.Duration (Axis Store)
open Intl.Duration.Styles
open Intl.Options (ascii)

abbrev Fields := List (String × Option Objects.Value)
inductive Query where
  | fields (xs : Fields)
  | keys (xs : List Text)

structure Trial where
  locales : Request
  bag : Bag
  query : Query

def Query.matches (s : Slots) : Query → Bool
  | .fields xs => xs.all (fun x => unbound x.1 && decide (s.project x.1 = x.2))
  | .keys xs => decide (s.names = xs)

def Trial.test (p : Trial) (two : Bool) :=
  match resolve (object p.bag) two with
  | some ⟨_,.ok s⟩ => Query.matches s p.query
  | _ => false

def Query.Answered (h : Store) (i : ObjectId) : Query → Prop
  | .fields xs => ∀ x ∈ xs, Intl.ResultField.Visible h i x.1 x.2
  | .keys xs => ∀ call, ∃ out j,
      Enumerate.Enumerates (Enumerate.ordinary Intl.ResultTable.factory call Assign.noBox) h
        (.enumerable .keys) (.object i) out ∧
      out.result = .normal j ∧ Intl.ResultTable.Readable out.heap j (xs.map Enumerate.spelling)

theorem answered {s : Slots} {q : Query} {h i locale numbers}
    (result : Returned h i s locale numbers) (ok : Query.matches s q = true) :
    Query.Answered h i q := by
  cases q with
  | keys xs => cases (of_decide_eq_true ok : s.names = xs); exact result.keys
  | fields xs =>
    intro x mem
    have hit := Bool.and_eq_true _ _ |>.mp ((checked_all _ xs).mp ok x mem)
    rw [← of_decide_eq_true hit.2]
    exact result.field _ hit.1

def Trial.Passed (p : Trial) (two : Bool) :=
  ∃ s, Success p.locales p.bag two s ∧ ∀ locale numbers,
    Query.Answered (returned p.bag s locale numbers) (atOptions p.bag).nodes.length p.query

theorem passed {p : Trial} {two} (ok : p.test two = true) : p.Passed two := by
  rw [Trial.test] at ok
  cases eq : resolve (object p.bag) two with
  | none => rw [eq] at ok;cases ok
  | some a =>
    obtain ⟨names,answer⟩ := a
    rw [eq] at ok
    cases answer with
    | error => cases ok
    | ok s =>
      have hit := success p.locales eq (s:=s) rfl
      exact ⟨s,hit,fun _ _ => answered (hit.output _ _) ok⟩

def amount (n : Nat) : Objects.Value := .primitive (.number (.ofNat n))

def precision (v : Option Nat) : Trial :=
  let x := v.map amount
  ⟨.en,some [("fractionalDigits",x.getD .undef)],.fields [("fractionalDigits",x)]⟩


def hours (f : Form) : Trial :=
  ⟨.empty,some [("hours",text f.name)],.fields (trail.map
    fun k => (k.name,some (text (predicted k).name)))⟩

def listedKeys (xs : List Text) : Trial :=
  ⟨.omitted,none,.keys xs⟩

end JsProof.Test262.IntlDurationStyles
