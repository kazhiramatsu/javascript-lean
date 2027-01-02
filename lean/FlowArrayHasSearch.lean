import FlowArrayHasOffset
import FlowClassSearchRun

/-! The length read is the only Get admitted by the search hooks.
The saved window survives any writes performed by ToNumber. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayHasComposition
open ArrayHas
open GeneratorMeta (V flag num key)
open IteratorCells.Id (source arrayCtor arrayProto)
open Objects (Heap ObjectId Key)
open Objects.Assign (lengthKey indexKey)
open Objects.Iteration
open Flow.Linear (Code effect machine require fetch)
variable {p : ArrayHas.Program} {h t : Memory} {k : Key}
open Flow.Linear (insist continue_eq lookup_eq sequence effect_of_implements)
open Flow.IndexSearch (Methods Models)
open Objects.ArraySearch (Offset Trail)

def read (i : ObjectId) (k : Key) : Code Memory (Objects.Completion V) :=
  insist (decide (i = source ∧ k = lengthKey)) <| .read fun s =>
    fetch (s.node i) fun o =>
      match o.own k with
      | some (.data v _ _ _) => .done (.normal v)
      | _ => .blocked "missing own length"

theorem read_effect (i : ObjectId) (k : Key) (s : Memory) :
    effect (read i k) s = readLength s i k := by
  rw [read,Flow.Linear.test,readLength]
  apply continue_eq
  intro _
  rw [effect]
  apply lookup_eq
  intro o
  cases o.own k with
  | none => rfl
  | some d => cases d <;> rfl

def offset (p : ArrayHas.Program) (v : V) : Code Memory (Objects.Completion Offset) :=
  (Flow.PatternActions.number (coercion p) (numbers p) v).bind fun status =>
    .done (status.map Objects.ArraySearch.truncate)

theorem offset_effect (p : ArrayHas.Program) (v : V) (s : Memory) :
    effect (offset p v) s = convert p s v := by
  rw [offset,sequence,effect_of_implements
    (Flow.PatternActions.number_iff (coercion_models p) v),convert]
  cases Objects.Strings.toNumber (numbers p) s v with
  | none => rfl
  | some pair => cases pair; rfl

def search (p : ArrayHas.Program) : Methods Events Empty Empty :=
  ⟨fun _ => .blocked "array receiver required",read,inquire,offset p⟩

theorem search_models (p : ArrayHas.Program) : Models machine (search p) (ops p) := by
  refine ⟨fun _ => Flow.Effect.Implements.blocked _,?_,?_,?_⟩
  · intro i k s out u
    rw [Flow.Linear.runs_iff,search,read_effect]
    rfl
  · intro i k s out u
    rw [Flow.Linear.runs_iff,search,inquire_effect]
    rfl
  · intro v s out u
    rw [Flow.Linear.runs_iff,search,offset_effect]
    rfl

def Captured (p : ArrayHas.Program) (h t : Memory) :=
  Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (Flow.IndexSearch.prepare (search p) (ops p) p.request) h)
    (Flow.VM.start (.done (.normal p.query)) t)

theorem captured_iff :
    Captured p h t ↔
      Objects.ArraySearch.prepare (ops p) h p.request = some (.normal p.query,t) :=
  Flow.Effect.Implements.trace (Flow.IndexSearch.prepare_iff (search_models p) p.request)

def Scanned (p : ArrayHas.Program) (h : Memory) (tr : Trail Events) :=
  Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (Flow.IndexSearch.run (search p) (ops p) p.request p.input.length) h)
    (Flow.VM.start (.done tr) tr.heap)

theorem scanned_iff {tr : Trail Events} :
    Scanned p h tr ↔
      Objects.ArraySearch.Searches (ops p) h p.request tr ∧ tr.keys.length ≤ p.input.length := by
  rw [Scanned,Flow.IndexSearch.visits (search_models p),and_iff_left rfl]

end JsProof.Test262.ArrayHasComposition
