import ObjectIntlFilterVisit
import ObjectIntlCanonicalResult

/-!
Apply SupportedLocales to a previously canonicalized list. Carry the
matcher as an arbitrary predicate, so no support set is presumed. The
omitted options case creates a null-prototype object. In the explicit
case the options argument has already been evaluated before the call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Filter
open Values (Text)
open Options (ascii)
open Canonical (Tags normal)
open Locales (text)

inductive Choice where
  | absent | lookup | fit
  deriving Repr, DecidableEq, Lean.ToExpr

def Choice.name : Choice → Text
  | .lookup => ascii "lookup"
  | .absent | .fit => ascii "best fit"

def Choice.property : Choice → Value
  | .absent => .undef
  | c => text c.name

def Choice.input (h : Memory) : Choice → Value
  | .absent => .undef
  | _ => .object h.nodes.length

def Choice.options (c : Choice) : Object :=
  match c with
  | .absent => {}
  | _ => record.put matcher (.fresh c.property)

def Choice.ready (h : Memory) (c : Choice) := (h.allocate c.options).2
def Choice.caller (h : Memory) : Choice → Memory
  | .absent => h
  | c => c.ready h

variable {h : Memory} {xs : Tags}

theorem Choice.chosen (c : Choice) : method c.property = some c.name := by cases c <;> rfl

theorem Choice.prepared (c : Choice) (h : Memory) :
    LocaleEntry.prepare (ops .plain) (c.caller h) (c.input h) = some (.normal h.nodes.length,c.ready h) :=
  by cases c <;> rfl

theorem Choice.read (c : Choice) (h : Memory) : Get (calls .plain) (c.ready h)
    h.nodes.length matcher (.object h.nodes.length) 3 (.normal c.property,c.ready h) := by
  have hit := Heap.node_allocate h c.options
  cases c with
  | absent => exact ⟨none,.missing hit rfl rfl,.absent⟩
  | lookup => exact ⟨_,.own hit (Object.own_put ..),.data⟩
  | fit => exact ⟨_,.own hit (Object.own_put ..),.data⟩

theorem mapped (xs : Tags) :
    xs.map (fun s => some (text s)) = (xs.map text).map some := by
  induction xs with
  | nil => rfl
  | cons a tail ih => exact congrArg (List.cons (some (text a))) ih

theorem returned (size : xs.length ≤ Arrays.maxLength) (h : Memory) :
    returnArray h xs = some (normal 5 h xs) := by
  rw [returnArray,mapped]
  exact (Canonical.created 5 h size).returned

theorem bounded (m : Match) (name : Text) (xs : Tags) :
    (filter m name xs).length ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    unfold filter at *
    rw [List.filter_cons]
    split
    · exact Nat.succ_le_succ ih
    · exact Nat.le_succ_of_le ih

structure Applied (h : Memory) (c : Choice) (xs : Tags) (m : Match) : Prop where
  prepared : LocaleEntry.prepare (ops .plain) (c.caller h) (c.input h) =
    some (.normal h.nodes.length,c.ready h)
  read : Get (calls .plain) (c.ready h) h.nodes.length matcher (.object h.nodes.length) 3
    (.normal c.property,c.ready h)
  selected : method c.property = some c.name
  length : (filter m c.name xs).length ≤ xs.length
  created : Canonical.Created 5 (c.ready h) (filter m c.name xs)
  result : applyFilter .plain (c.input h) (c.caller h) xs m =
    some (normal 5 (c.ready h) (filter m c.name xs))

theorem applied (h : Memory) (c : Choice) (m : Match) (size : xs.length ≤ Arrays.maxLength) :
    Applied h c xs m := by
  have le := bounded m c.name xs
  have ok := Nat.le_trans le size
  refine ⟨c.prepared h,c.read h,c.chosen,le,Canonical.created 5 _ ok,?_⟩
  rw [applyFilter,c.prepared]
  dsimp only [Bind.bind,Option.bind,Outcome.bind]
  rw [get_iff.mp (c.read h)]
  dsimp only [Bind.bind,Option.bind,Outcome.bind]
  rw [c.chosen]
  exact returned ok _

end JsProof.Objects.Intl.Filter
