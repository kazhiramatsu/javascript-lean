import ObjectIntlKeywordReadback

/-!
A row compares only the observations asked for at that call site.
Read the getter and the one-element array expectations separately. The
alias example additionally checks both the normalized tag and the slot.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Keyword
open Values (Text)

inductive Target where
  | tag (s : Text)
  | property (s : Text)
  | listed (s : Text)
  | pair (get array : Text)
  | alias (tag get : Text)
  deriving DecidableEq, Repr, Lean.ToExpr

def Target.Holds (k : Field) (e : Entry) : Target → Prop
  | .tag t => e.tag k = t
  | .property t => e.value = t
  | .listed t => [e.value] = [t]
  | .pair s t => e.value = s ∧ [e.value] = [t]
  | .alias t s => e.tag k = t ∧ e.value = s

def Target.check (k : Field) (e : Entry) : Target → Bool
  | .tag t => decide (e.tag k = t)
  | .property t | .listed t => decide (e.value = t)
  | .pair s t => decide (e.value = s ∧ e.value = t)
  | .alias t s => decide (e.tag k = t ∧ e.value = s)

theorem Target.checked {k e target} (ok : check k e target = true) : Holds k e target := by
  cases target with
  | tag _ | property _ | alias _ _ => rw [Holds]; exact of_decide_eq_true ok
  | listed s => exact congrArg (fun x => [x]) (of_decide_eq_true ok)
  | pair s t =>
    have h : e.value = s ∧ e.value = t := of_decide_eq_true ok
    exact ⟨h.1,congrArg (fun x => [x]) h.2⟩

structure Row where
  field : Field
  tag : Text
  opt : Supplied
  target : Target
  deriving DecidableEq, Repr, Lean.ToExpr

def Row.verify (r : Row) :=
  (make r.field r.tag r.opt.value).any fun e => Target.check r.field e r.target

def Row.Holds (r : Row) :=
  ∃ e, Built r.field r.tag r.opt e ∧ Readable r.field e ∧ Target.Holds r.field e r.target

theorem checked {r : Row} (ok : r.verify = true) : r.Holds := by
  rw [Row.verify] at ok
  cases eq : make r.field r.tag r.opt.value with
  | none => rw [eq] at ok; cases ok
  | some e =>
    rw [eq] at ok
    exact ⟨e,built eq,readable _ _,Target.checked ok⟩

inductive Completed : List Row → Prop where
  | done : Completed []
  | step {r : Row} : r.Holds → Completed rs → Completed (r::rs)

theorem completed {rows} (ok : List.all rows Row.verify = true) : Completed rows := by
  induction rows with
  | nil => exact .done
  | cons r rs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    exact .step (checked ok.1) (ih ok.2)

end JsProof.Objects.Intl.Keyword
