import FlowClassLineage
import FlowArrayFromCellsQuery

/-! Check ordinary arrays by lineage and each literal occurrence.
Distinguish holes from own properties containing undefined. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorCellsComposition
open Flow.Linear (Code effect machine fetch insist require sequence isolate)
open Flow (Runs)
open Objects (ObjectId Key Calls)
open Values (Datum)
open Objects.Iteration
open Objects.Assign (indexKey lengthKey)
open IteratorCells
open GeneratorMeta (V key)
variable {p : IteratorCells.Program} {h t : Memory} {out : IteratorCells.End}
  {i j n : Nat} {v : Datum} {ys : Elements}
open Flow.Linear.Query (eval then_iff require_iff)

def isArray (h : Memory) (i : ObjectId) : Code Unit Unit :=
  (read h Id.arrayCtor (key "prototype")).bind fun
  | .object parent => (isolate h (Flow.PrototypeGraph.contains i parent)).bind fun r =>
    insist r.1 (.done ())
  | _ => .blocked "non-object prototype"

theorem isArray_iff : eval (isArray h i) = some () ↔ belongs h i = true := by
  rw [isArray,Flow.Linear.Query.bind,read_eq,belongs]
  cases Indexed.read h Id.arrayCtor (key "prototype") with
  | none => exact ⟨fun z => (nomatch z),fun z => (nomatch z)⟩
  | some v =>
    cases v with
    | object parent =>
      dsimp only [Bind.bind,Option.bind]
      rw [Flow.Linear.Query.bind,Flow.Linear.Query.run,Flow.PrototypeGraph.contains_effect,
        decide_eq_true_eq]
      cases Objects.Lineage.contains h i parent with
      | none => exact ⟨fun z => (nomatch z),fun z => (nomatch z)⟩
      | some b =>
        dsimp only [Option.map_some,Bind.bind,Option.bind]
        rw [require_iff,Option.some.injEq]
        exact and_iff_left rfl
    | _ => exact ⟨fun z => (nomatch z),fun z => (nomatch z)⟩

def entry (h : Memory) (i : Nat) (a : Observation) :=
  equal h i (indexKey a.1) (.primitive a.2)

theorem at_iff (a : Observation) : eval (entry h i a) = some () ↔ sameAt h i a = true := by
  rw [entry,equal_iff,sameAt,decide_eq_true_eq]

theorem length_iff :
    eval (equal h i lengthKey (.primitive v)) = some () ↔ sameLength h i v = true := by
  rw [equal_iff,sameLength,decide_eq_true_eq]

def check (h : Memory) (i : Nat) (s : IteratorCells.Source) (v : Datum)
    (entries : List Observation) : Code Unit Unit :=
  (equal h i lengthKey (.primitive v)).bind fun _ =>
  (Flow.Series.compile (entry h i) entries).bind fun _ =>
    match s with
    | .array _ => insist (i != Id.source) (isArray h i)
    | _ => .done ()

theorem check_iff {s : IteratorCells.Source} {entries} :
    eval (check h i s v entries) = some () ↔ IteratorCells.observed h i s v entries = true := by
  unfold check IteratorCells.observed
  rw [then_iff,length_iff,then_iff,Flow.Linear.Query.every at_iff,
    Bool.and_eq_true,Bool.and_eq_true,and_assoc]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  cases s with
  | array => rw [require_iff,isArray_iff,Bool.and_eq_true]
  | _ => exact ⟨fun _ => rfl,fun _ => rfl⟩

def dense (h : Memory) (i n : Nat) : Code Unit Unit :=
  fetch (h.node i) fun o => each (fun k =>
    insist (decide (o.own (indexKey k) = some (.fresh .undef))) (.done ())) n

theorem dense_iff : eval (dense h i n) = some () ↔ filled h i n = true := by
  rw [dense,Flow.Linear.Query.lookup,filled]
  cases h.node i with
  | none => exact ⟨fun z => (nomatch z),fun z => (nomatch z)⟩
  | some o =>
    apply each_iff
    intro k
    rw [require_iff]
    exact and_iff_left rfl

def lengthAndElements (h : Memory) (i n : Nat) (ys : Elements) :=
  let (j,t) := h.allocate (literal ys)
  (equal h i lengthKey (.primitive (.number (.ofNat n)))).bind fun _ =>
    insist (decide (n = ys.length)) (compare t i j i)

theorem lengthAndElements_iff :
    eval (lengthAndElements h i n ys) = some () ↔ atLength h i n ys = true := by
  unfold lengthAndElements atLength
  dsimp only
  rw [then_iff,length_iff,require_iff,compare_iff,Bool.and_eq_true,Bool.and_eq_true]

end JsProof.Test262.IteratorCellsComposition
