import ObjectIntlFilterRealm
import ObjectIntlLanguageEntry
import ObjectIntlOptionRange

/-!
ECMA-402 §§9.2.1 and 9.2.9. Omitted locales and an explicit
empty literal both yield an empty priority list. Still coerce options
and obtain localeMatcher. Return an ordinary fresh Array even if no
tag or host-provided match function was consulted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Filter
open Values (Text)
open Options (ascii)
open ArrayCallback.Dense (buffer)
open ArraySearch (truncate toLength)

inductive Request where
  | omitted | empty
  deriving Repr, Lean.ToExpr, DecidableEq

def Request.value : Request → Value
  | .omitted => .undef
  | .empty => .object 9

abbrev Match := Text → Text → Bool

def filter (matchesLocale : Match) (method : Text) (tags : List Text) :=
  tags.filter (matchesLocale method)

def canonical (mode : Mode) (h : Memory) : Request → Option (List Text)
  | .omitted => some []
  | .empty => do
    let (.normal i,t) ← ArraySearch.toObject (ops mode) h (.object 9) | none
    let (.normal (.primitive (.number n)),_) ← (ops mode).get t i Assign.lengthKey | none
    guard (toLength (truncate n) = 0)
    return []

def method (v : Value) : Option Text := do
  if v = .undef then return ascii "best fit"
  let .normal s ← Options.Range.codec.asText v | none
  guard (s = ascii "lookup" ∨ s = ascii "best fit")
  return s

def returnArray (h : Memory) (tags : List Text) : Option (Outcome State Value) := do
  let o ← Arrays.literal (some 5) (tags.map (fun s => some (Locales.text s)))
  let (id,t) := h.allocate o
  return (.normal (.object id),t)

def applyFilter (mode : Mode) (options : Value) (h : Memory) (locales : List Text)
    (matchesLocale : Match) : Option (Outcome State Value) := do
  let box ← LocaleEntry.prepare (ops mode) h options
  box.bind fun i t => do
    let read ← get (calls mode) t i matcher (.object i) 3
    read.bind fun v u => do
      let choice ← method v
      returnArray u (filter matchesLocale choice locales)

/-- A static method has no receiver-sensitive path. -/
def run (mode : Mode) (_this : Value) (input : Request) (options : Value)
    (matchesLocale : Match) : Option (Outcome State Value) := do
  let request ← canonical mode (start mode) input
  applyFilter mode options (start mode) request matchesLocale

def zero (h : Memory) : Outcome State Value :=
  (.normal (.object h.nodes.length),(h.allocate array).2)

def brands (id : ObjectId) : Arrays.Brands State :=
  ⟨fun _ i => decide (i = id ∨ i = 9),fun _ _ => .ordinary⟩

structure Created (h : Memory) : Prop where
  fresh : h.node h.nodes.length = none
  selected : returnArray h [] = some (zero h)
  allocated : (zero h).2.node h.nodes.length = some array
  arrayClass : Arrays.Classifies (brands h.nodes.length) (zero h).2
    (.object h.nodes.length) (.normal true)
  length : ∀ call, Get call (zero h).2 h.nodes.length Assign.lengthKey (.object h.nodes.length) 1
    (.normal (ArrayCallback.indexValue 0),(zero h).2)
  parent : array.prototype = some 5
  preserved : (zero h).2.extra = h.extra

theorem created (h : Memory) : Created h := by
  have live : (zero h).2.node h.nodes.length = some array := Heap.node_allocate h array
  exact ⟨Heap.allocate_fresh h array,rfl,live,
    .array live (decide_eq_true (Or.inl rfl)),
    fun _ => ⟨_,.own live (show array.own Assign.lengthKey =
      some (.data (ArrayCallback.indexValue 0) true false false) from rfl),.data⟩,rfl,rfl⟩

theorem emptyLength (mode : Mode) :
    Get (calls mode) (start mode) 9 Assign.lengthKey (.object 9) 1
      (.normal (ArrayCallback.indexValue 0),start mode) := by
  cases mode <;> exact get_iff.mpr (by rfl)

theorem noTags (mode : Mode) (input : Request) : canonical mode (start mode) input = some [] := by
  cases input with
  | omitted => rfl
  | empty =>
    have len : (ops mode).get (start mode) 9 Assign.lengthKey =
        some (.normal (ArrayCallback.indexValue 0),start mode) := get_iff.mp (emptyLength mode)
    rw [canonical]
    dsimp only [ArraySearch.toObject,Bind.bind,Option.bind]
    rw [len]
    dsimp only [ArrayCallback.indexValue, Bind.bind, Option.bind]
    rw [ArraySearch.length_nat (n:=0) (Nat.zero_le _)]
    rfl

end JsProof.Objects.Intl.Filter
