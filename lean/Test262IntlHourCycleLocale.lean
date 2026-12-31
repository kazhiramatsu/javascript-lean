import Test262IntlHourCycleLoop

/-!
Changing the best-fit hour component cannot change the locale.
When a supplied Boolean forces hc to null, a conflicting Unicode
extension is discarded. Choosing the same option preserves it.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlHourCycle
open Values (Text Number)
open Objects


open Intl.HourCycle
open Intl.Options (ascii field)

open Intl.CollatorRequested (Base)
open Intl.CurrencyBase (getLocaleBaseName)

def pair (x : Code) := Request.mk (some .h23) (some x) none
def Addressed (b : Text) (d : Data) (x : Code) (expected : Text) :=
  locale b (pair x) = expected ∧
  Registers b d (pair x) .numeric (some x)

def LocaleRows := ∀ d, Addressed (ascii "en") d .h11 (ascii "en") ∧
    Addressed (ascii "en") d .h23 (value (ascii "en") .h23)

theorem rows : LocaleRows :=
  fun _ => ⟨⟨rfl,registers rfl⟩,⟨rfl,registers rfl⟩⟩

def conditional (extension clock flag : Bool) : Request :=
  ⟨if extension then some .h11 else none,
    if clock then some .h23 else none,
    if flag then some false else none⟩

def outcome (b : Base) (extension clock flag : Bool) :=
  if extension && !clock && !flag then value b.tag .h11 else b.tag

def visit (b : Base) (d : Data) (q : Request) (f : Form) (expected : Text) : Prop :=
  Intl.DateAccess.Visited (f.entries ++ toggles true q) ∧
  ∀ hasHour, Inspected expected (visible d q hasHour) ∧ locale b.tag q = expected

def LocaleHelper :=
  ∀ b : Base, getLocaleBaseName b.tag = some b.tag ∧
    Inspected b.tag none ∧
    ∀ d ext hc flag, let q := conditional ext hc flag
    visit b d q .padded (outcome b ext hc flag) ∧
    visit b d q .missing (outcome b ext hc flag)

theorem issued (b : Base) (d : Data) (ext hc flag) (f : Form) :
    visit b d (conditional ext hc flag) f (outcome b ext hc flag) := by
  refine ⟨Intl.DateAccess.visited _,fun _ => ⟨inspected _ _,?_⟩⟩
  cases ext <;> cases hc <;> cases flag <;> rfl

theorem helper : LocaleHelper :=
  fun b => ⟨Intl.CollatorRequested.helper b,inspected _ _,fun _ _ _ _ =>
    ⟨issued _ _ _ _ _ _,issued _ _ _ _ _ _⟩⟩

end JsProof.Test262.IntlHourCycle
