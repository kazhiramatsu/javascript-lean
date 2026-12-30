import ObjectIntlDateClip
import ObjectIntlDatePlainArray

/-!
Partition values for successfully clipped millisecond inputs. The abstract partition may vary with method, options and locale. An array-producing method receives the standard representability bound. Range errors allocate a fresh object in the heap left by the conversions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DateClip
open Values (Number Text)
open DatePlain (Entry Produced)

structure Pattern where
  entries : Window → List Entry
  room : ∀ w, (entries w).length ≤ Arrays.maxLength

inductive Answer where
  | string (units : Text)
  | array (parts : List Entry)

def format (data : Pattern) (parts : Bool) (w : Window) :=
  if parts then Answer.array (data.entries w)
  else Answer.string (DatePlain.render (data.entries w))

def typeOf : Answer → String
  | .string _ => "string"
  | .array _ => "object"

def expected (parts : Bool) := if parts then "object" else "string"
def Built : Answer → Prop
  | .string _ => True
  | .array xs => Produced xs

theorem built (data : Pattern) (parts : Bool) (w : Window) :
    Built (format data parts w) ∧ typeOf (format data parts w) = expected parts := by
  cases parts with
  | false => exact ⟨trivial,rfl⟩
  | true => exact ⟨DatePlain.produced (data.room _),rfl⟩

variable {S : Type}

def Returned (parts : Bool) (x : Number) (y : Option Number) (win : Window) : Prop :=
  (∀ (brand : Slots) i, brand i Service.dateTime.name = true →
    ∀ (S : Type) (ops : Strings.Ops S) proto (h : Heap S),
    run brand i ops proto h x y parts = some (.normal win,h)) ∧
  ∀ data, Built (format data parts win) ∧ typeOf (format data parts win) = expected parts

def Raised (parts : Bool) (x : Number) (y : Option Number) : Prop :=
  ∀ (brand : Slots) i, brand i Service.dateTime.name = true →
    ∀ (S : Type) (ops : Strings.Ops S) proto (h : Heap S),
    ∃ t, run brand i ops proto h x y parts = some (.throwValue (.object h.nodes.length),t) ∧
      h.node h.nodes.length = none ∧ t.node h.nodes.length = some {prototype:=some proto}

theorem returned {x y w} (ok : inputs x y = some w) (parts) : Returned parts x y w := by
  refine ⟨?_,fun data => built data parts w⟩
  intro brand i valid S ops proto h
  rw [execute valid,ok];rfl

theorem raised {x y} (bad : inputs x y = none) (parts) : Raised parts x y := by
  intro brand i valid S ops proto h
  refine ⟨(Endpoints.raise proto h).2,?_,Endpoints.fresh proto h⟩
  rw [execute valid,bad];rfl

theorem agrees {x y a b} (eq : inputs x y = inputs a b)
    {brand : Slots} {i} (valid : brand i Service.dateTime.name = true)
    (ops : Strings.Ops S) proto (h : Heap S) parts :
    run brand i ops proto h x y parts = run brand i ops proto h a b parts := by
  rw [execute valid,execute valid,eq]

end JsProof.Objects.Intl.DateClip
