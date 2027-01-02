import FlowResizeFloatImage
import FlowClassSearchRun

/-! Array search uses an ordinary indexed surface. Preserve the
distinction between a missing key and a present NaN value. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeFloat
open IteratorFloat (Entry Assertion Contents item state span room layout assign fill blank)
open IteratorResize (owner)
open TypedArrayResize (format)
open Objects.TypedArrays (Element)
open Objects.DataViews (Bytes zeros Encoding Update Admits Stores)
open Flow.Linear (Code machine effect require require_iff fetch isolate)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e : Element} {le : Bool} {n i : Nat} {h t u : Bytes}
  {p : IteratorFloat.Program} {x : Entry} {xs : List Entry} {a : Assertion}
  {checks : List Assertion} {data : Contents}
open Objects.Assign (lengthKey)
open Objects (Heap)
open GeneratorMeta (V num)
open Flow.Effect (Implements)

def read (p : IteratorFloat.Program) (i : Nat) (k : Objects.Key) :
    Code (Heap Unit) (Objects.Completion V) :=
  require (i = owner) <|
    if k = lengthKey then .done (.normal (num p.size))
    else fetch k.arrayIndex fun j =>
      .done (.normal (if j < p.size then item (p.contents j) else .undef))

def has (p : IteratorFloat.Program) (i : Nat) (k : Objects.Key) :
    Code (Heap Unit) (Objects.Completion Bool) :=
  require (i = owner) <| fetch k.arrayIndex fun j => .done (.normal (decide (j < p.size)))

def convert : V → Code (Heap Unit) (Objects.Completion Objects.ArraySearch.Offset)
  | .primitive (.number n) => .done (.normal (Objects.ArraySearch.truncate n))
  | _ => .blocked "expected a numeric index"

def methods (p : IteratorFloat.Program) : Flow.IndexSearch.Methods Unit Empty Empty :=
  ⟨fun _ => .blocked "unexpected receiver",read p,has p,convert⟩

theorem read_eq (p : IteratorFloat.Program) (i : Nat) (k : Objects.Key) (mem : Heap Unit) :
    effect (read p i k) mem = p.get mem i k := by
  rw [read,Flow.Linear.require_eq,IteratorFloat.Program.get]
  cases (guard (i = owner) : Option Unit) with
  | none => rfl
  | some u =>
    cases u
    by_cases len : k = lengthKey
    · rw [ite_eq_left len]
      change some (_,mem) = if k = lengthKey then _ else _
      rw [ite_eq_left len];rfl
    · rw [ite_eq_right len]
      change effect _ mem = if k = lengthKey then _ else _
      rw [ite_eq_right len,Flow.Linear.lookup];rfl

theorem has_eq (p : IteratorFloat.Program) (i : Nat) (k : Objects.Key) (mem : Heap Unit) :
    effect (has p i k) mem = p.has mem i k := by
  rw [has,Flow.Linear.require_eq,IteratorFloat.Program.has]
  cases (guard (i = owner) : Option Unit) with
  | none => rfl
  | some u => cases u;exact Flow.Linear.lookup ..

theorem models (p : IteratorFloat.Program) :
    Flow.IndexSearch.Models machine (methods p) p.ops := by
  constructor
  · exact fun _ => Implements.blocked _
  · intro i k h answer t
    rw [Flow.Linear.runs_iff]
    change effect (read p i k) h = _ ↔ p.get h i k = _
    rw [read_eq]
  · intro i k h answer t
    rw [Flow.Linear.runs_iff]
    change effect (has p i k) h = _ ↔ p.has h i k = _
    rw [has_eq]
  · intro v h answer t
    rw [Flow.Linear.runs_iff]
    cases v with
    | object | symbol => exact Iff.rfl
    | primitive d => cases d <;> exact Iff.rfl

end JsProof.Test262.ResizeFloat
