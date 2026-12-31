import ObjectIntlDateAccess
import ObjectIntlResultField
import ObjectIntlCalendarChoiceOptions

/-!
ECMA-402 §11.1.2, §9.2.7 and §11.2.3. hc data includes null
and the four possible cycles. A present Boolean hour12 forces an
explicit null in the options record even if no hourCycle key was
supplied. A later pattern decision only affects the returned slots.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.HourCycle
open Values (Text)
open Options (ascii field)

inductive Code
  | h11 | h12 | h23 | h24
  deriving DecidableEq, Repr, Lean.ToExpr

def Code.id : Code → Text
  | .h11 => ascii "h11" | .h12 => ascii "h12"
  | .h23 => ascii "h23" | .h24 => ascii "h24"

def codes := [Code.h11,.h12,.h23,.h24]
def shortCodes := [Code.h11,.h12]
def longCodes := [Code.h23,.h24]

def Code.short : Code → Bool
  | .h11 | .h12 => true
  | .h23 | .h24 => false

theorem accepted (x : Code) :
    LocaleOptions.inType x.id = true ∧ x ∈ codes ∧
    shortCodes.any (fun k => ArraySearch.equal .includes
      (Locales.text k.id) (Locales.text x.id)) = x.short := by
  cases x <;> exact ⟨rfl,by decide,rfl⟩

structure Data where
  regular : Code
  twelve : Code
  twentyFour : Code
  early : twelve.short = true
  late : twentyFour.short = false

structure Request where
  extension : Option Code := none
  clock : Option Code := none
  hour12 : Option Bool := none
  deriving Repr, Lean.ToExpr, DecidableEq

def value (base : Text) (x : Code) := base ++ (ascii "-u-hc-" ++ x.id)

def requested (base : Text) (q : Request) :=
  (q.extension.map (value base)).getD base

def Request.modify (q : Request) : Option (Option Code) :=
  if q.hour12.isSome then some none else q.clock.map some

structure Choice where
  hc : Option Code
  keep : Bool
  deriving Repr, Lean.ToExpr

def select (q : Request) : Choice :=
  let earlier : Choice := ⟨q.extension,q.extension.isSome⟩
  match q.modify with
  | none => earlier
  | some c => if c = earlier.hc then earlier else ⟨c,false⟩

def locale (base : Text) (q : Request) :=
  if (select q).keep then requested base q else base

def cycle (d : Data) (q : Request) :=
  match q.hour12 with
  | some true => d.twelve
  | some false => d.twentyFour
  | none => (select q).hc.getD d.regular

def visible (d : Data) (q : Request) (hasHour : Bool) :=
  if hasHour then some (cycle d q) else none

theorem modified (e c b) : select ⟨e,c,some b⟩ = ⟨none,false⟩ := by
  cases e <;> rfl

theorem preferred (d : Data) (base e c b) :
    locale base ⟨e,c,some b⟩ = base ∧
    (cycle d ⟨e,c,some b⟩).short = b := by
  constructor
  · rw [locale,modified];rfl
  · cases b with
    | false => exact d.late
    | true => exact d.early

theorem unicode (d : Data) (base x) :
    let q := Request.mk (some x) none none
    locale base q = value base x ∧ cycle d q = x := ⟨rfl,rfl⟩

theorem supplied (d : Data) (base e x) :
    let q := Request.mk e (some x) none
    locale base q = (if e = some x then value base x else base) ∧ cycle d q = x := by
  cases e with
  | none => exact ⟨rfl,rfl⟩
  | some y => cases x <;> cases y <;> exact ⟨rfl,rfl⟩

theorem absent (d q) : visible d q false = none := rfl

end JsProof.Objects.Intl.HourCycle
