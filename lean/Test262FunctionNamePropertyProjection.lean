import Test262FunctionNamePropertyKeys

/-! Construct a projected heap for the observed members. Each member
has its own identity. The host is slot zero. Slots one through ten
are the name-bearing function objects. A method-only projection can
omit the decimal key. No body is called. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionNameProperty
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme Input)
open FunctionAnonymousBinding (scanBody)
open FunctionNameFor (Sample Form Checked checked title Created created)
open FunctionMetadata (Role Label Resolved)
open Objects.RegExpDisplay (Original Render)

def methods : List Name :=
  [.prop,.literal,.empty,.five,.iterator,.foo,.hollow,.unseen,.pattern]
def labels : List Name :=
  [.prop,.literal,.empty,.five,.point,.iterator,.foo,.hollow,.unseen,.pattern]

def Name.id : Name → ObjectId
  | .prop => 1
  | .literal => 2
  | .empty => 3
  | .five => 4
  | .point => 5
  | .iterator => 6
  | .foo => 7
  | .hollow => 8
  | .unseen => 9
  | .pattern => 10

theorem unique {x y : Name} (eq : x.id = y.id) : x = y := by
  cases x <;> cases y <;> first | rfl | cases eq

def install (r : Render) (d : Name → Descriptor) : List Name → Object → Object
  | [],o => o
  | k::ks,o => install r d ks (o.put (k.keyAt r) (d k))

theorem previous (r : Render) (d : Name → Descriptor) (o : Object) (ks : List Name)
    (seen : o.own (k.keyAt r) = some (d k)) :
    (install r d ks o).own (k.keyAt r) = some (d k) := by
  induction ks generalizing o with
  | nil => exact seen
  | cons j js ih =>
    apply ih
    by_cases eq : k = j
    · subst j
      exact Object.own_put ..
    · rw [Object.own_put_other _ (different r eq)]
      exact seen

theorem installed (r : Render) (d : Name → Descriptor) (o : Object)
    (found : k ∈ ks) : (install r d ks o).own (k.keyAt r) = some (d k) := by
  induction found generalizing o with
  | head => rw [install]; exact previous _ _ _ _ (Object.own_put ..)
  | tail _ _ ih => exact ih _

def store (o : Object) (f : Name → Object) : FunctionSurface.Store :=
  ⟨[o,f .prop,f .literal,f .empty,f .five,f .point,
    f .iterator,f .foo,f .hollow,f .unseen,f .pattern],()⟩

theorem slot (o : Object) (f : Name → Object) (k : Name) :
    (store o f).node k.id = some (f k) := by cases k <;> rfl

def titleSlot (r : Render) (f : FunctionMetadata.FunctionValue) (role : Role)
    (k : Name) := f.slots (k.display r) role

theorem title_get (o : Object) (r : Render) (f : FunctionMetadata.FunctionValue)
    (role : Role) (k : Name) :
    let h := store o (titleSlot r f role)
    Get FunctionSurface.call h k.id (key "name") (.object k.id) 1
      (.normal (.primitive (.text (f.title (k.display r) role))),h) :=
  ⟨_,.own (slot ..) (FunctionMetadata.slots_name ..),.data⟩

end JsProof.Test262.FunctionNameProperty
