import ObjectIntlHourCycleDefault
import ObjectIntlDateStylePolicy

/-!
The dateStyle and timeStyle fields are direct. Separately
track whether the selected format actually contains an hour. This
is a condition on the host pattern, especially under BestFit.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.HourCycle
open Values (Text)
open Options (ascii field)

open ArrayCallback (boolean)
open Locales (text)

inductive Width
  | full | long | medium | short
  deriving Repr, Lean.ToExpr, DecidableEq

def widths := [Width.full,.long,.medium,.short]
def Width.label : Width → Text
  | .full => ascii "full" | .long => ascii "long"
  | .medium => ascii "medium" | .short => ascii "short"

def fieldOf (time : Bool) : DateStyle.Field := if time then .time else .date

theorem direct (time : Bool) (w : Width) :
    DateStyle.Checked (fieldOf time) ⟨.text w.label,some (.string w.label)⟩ := by
  apply DateStyle.checked
  cases time <;> cases w <;> kernel_rfl

inductive Form where
  | style (time : Bool) (width : Width)
  | numeric | missing | padded
  deriving Repr, Lean.ToExpr, DecidableEq

def Form.hour : Form → Bool
  | .style time _ => time
  | .numeric | .padded => true
  | .missing => false

def Form.entries : Form → List (String × Value)
  | .style time w => [((fieldOf time).key,text w.label)]
  | .numeric => [("hour",text (ascii "numeric"))]
  | .padded => [("hour",text (ascii "2-digit"))]
  | .missing => []

def toggles (explicit : Bool) (q : Request) : List (String × Value) :=
  let bool := match q.hour12 with
    | none => if explicit then [("hour12",Value.undef)] else []
    | some x => [("hour12",boolean x)]
  let cycle := match q.clock with
    | none => if explicit then [("hourCycle",Value.undef)] else []
    | some x => [("hourCycle",text x.id)]
  bool ++ cycle

def entries (f : Form) (q : Request) : List (String × Value) :=
  if f = .missing then (toggles false q).reverse else f.entries ++ toggles false q

structure Pattern (f : Form) (selected : Bool) : Prop where
  available : selected = f.hour

structure Shown (d : Data) (q : Request) (f : Form) (hc : Option Code) : Prop where
  access : DateAccess.Visited (entries f q)
  projected : ∀ selected, Pattern f selected → visible d q selected = hc

theorem shown {d q f h} (eq : visible d q f.hour = h) : Shown d q f h := by
  refine ⟨DateAccess.visited _,fun found p => ?_⟩
  rw [p.available]
  exact eq

end JsProof.Objects.Intl.HourCycle
