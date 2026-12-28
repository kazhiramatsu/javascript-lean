import Test262RegExpSourceRealm

/-! Call the extracted getter with the original receiver. A symbol
and every other primitive must fail the object check. Empty arrays,
plain objects, arguments objects and closures have no RegExp slots.
The sole unbranded exception is the intrinsic prototype itself. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSource
open Objects
open StringFlags (prototype)
open RegExpDisplay (Slots Render source calls empty)
open RegexpFlagAccess (Receiver realized)

def flags (slot : Slots) := fun i => (slot i).map RegExpDisplay.Original.flags

theorem missing (ok : flags slot i = none) : slot i = none := by
  unfold flags at ok
  cases hit : slot i with
  | none => rfl
  | some => rw [hit] at ok;cases ok

def answer : Receiver → Objects.Completion Objects.Value
  | .prototype => .normal (.primitive (.text empty))
  | _ => .typeError

theorem classified {x : Receiver} (denotes : x.Denotes (flags slots) v) (render : Render) :
    source prototype slots render v = answer x := by
  cases x with
  | primitive => cases denotes;rfl
  | symbol => obtain ⟨_,rfl⟩ := denotes;rfl
  | prototype =>
    obtain ⟨rfl,absent⟩ := denotes
    exact RegExpDisplay.prototype (missing absent) render
  | other =>
    obtain ⟨_,rfl,different,absent⟩ := denotes
    exact RegExpDisplay.other (missing absent) different render

structure Statement where
  receiver : Receiver
  expected : Objects.Completion Objects.Value
  deriving Repr, Lean.ToExpr

def Statement.check (s : Statement) := decide (answer s.receiver = s.expected)

def Observed (s : Statement) :=
  (∃ v, s.receiver.Denotes (fun _ => none) v) ∧
  ∀ slot v, s.receiver.Denotes (flags slot) v →
    ∀ render h, calls prototype fn slot render StringScripts.getter fn v [] h = (s.expected,h)

theorem observed (ok : Statement.check s = true) : Observed s := by
  refine ⟨realized _,?_⟩
  intro slot v denotes render h
  rw [RegExpDisplay.forwarded,classified denotes,of_decide_eq_true ok]

abbrev Program := List Statement

inductive Trace : Program → Prop where
  | nil : Trace []
  | step : Observed s → Trace tail → Trace (s :: tail)

theorem traced {p : Program} (ok : p.all Statement.check = true) : Trace p := by
  induction p with
  | nil => exact .nil
  | cons s ss ih =>
    rw [List.all_cons] at ok
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
    exact .step (observed first) (ih rest)

def check (p : Program) := !p.isEmpty && p.all Statement.check
def Verified (p : Program) := Extracted ∧ p.isEmpty = false ∧ Trace p

theorem verified (ok : check p = true) : Verified p := by
  rw [check,Bool.and_eq_true_iff,Bool.not_eq_true'] at ok
  exact ⟨extracted,ok.1,traced ok.2⟩

end JsProof.Test262.RegExpSource
