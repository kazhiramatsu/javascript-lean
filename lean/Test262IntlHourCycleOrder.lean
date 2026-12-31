import Test262IntlHourCycleLocale

/-!
The source schedule issues the four extension cases before
all four options, then the three conflicting combinations. Descriptor
verification is optional and destructive. A fresh object is used for
the next iteration.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlHourCycle
open Values (Text Number)
open Objects


open Intl.HourCycle
open Intl.Options (ascii field)

inductive Phase
  | extension (x : Code)
  | option (x : Code)
  | replace | direct | tagged
  deriving Repr, DecidableEq

def Phase.base : Phase → Text
  | .extension _ => de
  | .option _ | .replace => us
  | .direct | .tagged => fr

def Phase.query : Phase → Request
  | .extension x => {extension:=some x}
  | .option x => {clock:=some x}
  | .replace => ⟨some .h12,some .h23,none⟩
  | .direct => ⟨none,some .h23,some true⟩
  | .tagged => ⟨some .h24,none,some true⟩

def Phase.answer (d : Data) : Phase → Code
  | .extension x | .option x => x
  | .replace => .h23
  | .direct | .tagged => d.twelve

def Phase.probe (f : Form) (p : Phase) : Bool :=
  match f,p with
  | .numeric,_ => true
  | .style true _,.extension _ => false
  | .style true _,_ => true
  | _,_ => false

def operations :=
  codes.map Phase.extension ++ codes.map Phase.option ++ [.replace,.direct,.tagged]

def quantity (f : Form) := (operations.filter (Phase.probe f)).length * 2

theorem counts : operations.length = 11 ∧ quantity .numeric = 22 ∧
    ∀ w, quantity (.style true w) = 14 ∧ quantity (.style false w) = 0 :=
  ⟨rfl,rfl,fun _ => ⟨rfl,rfl⟩⟩

structure Call (f : Form) (p : Phase) (d : Data) : Prop where
  read : Registers p.base d p.query f (showWhen f (p.answer d))
  writes : p.probe f = true → ∀ h : Classes.Store,
    let t := h.allocate (fields (locale p.base p.query) (showWhen f (p.answer d)))
    ∃ after, IntlResolved.Tested h.nodes.length t.2 (expected (p.answer d)) after

theorem call (f p d) : Call f p d := by
  have single : Registers p.base d p.query f (showWhen f (p.answer d)) := by
    cases p <;> exact registers rfl
  refine ⟨single,fun ok => single.result.verifyBoth _ ?_⟩
  cases f with
  | style time w =>
    cases time with
    | true => rfl
    | false => cases p <;> cases ok
  | missing => cases p <;> cases ok
  | _ => rfl

inductive Visit (f : Form) (host : Text → Data) : List Phase → Prop
  | done : Visit f host []
  | step : Call f p (host p.base) → Visit f host ps → Visit f host (p::ps)

theorem visits (f host) : Visit f host operations := by
  suffices all : ∀ ps, Visit f host ps from all _
  intro ps
  induction ps with
  | nil => exact .done
  | cons p ps ih => exact .step (call ..) ih

end JsProof.Test262.IntlHourCycle
