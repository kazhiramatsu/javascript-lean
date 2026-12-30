import Test262TemporalEraValidationTable

/-!
Allocate the second array only if the declaration appears.
Its identity and contents survive the entire first group of calls.
Keep the original array length and all the data descriptors.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalEraValidation
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Civil EraValidation
open TemporalTypes (TypeErrorInfo Fault)
open TemporalInvalid (Realm Site)
open GeneratorMeta (ascii key str)
open TemporalLunarDelta (numeric present allRead)
open Objects.Intl hiding Request
open TemporalTypes (Global Caught)
open TemporalMonthBound (LiteralObject literal)
open TemporalMonthCap (Allocated Dense allocate)
open TemporalLunarDelta (Preserves)

variable {g : Scenario} {a : Row} {p : Program} {f : Fault}
variable {q : Request} {v : Payload} {yes : Bool}
variable {S : Type} {w u t : World S} {r : Realm} {e : TypeErrorInfo} {i j n : Nat}
variable {rs : List Row} {h h' : Heap S} {vs : List Objects.Value} {value : Objects.Value}

def names (rs : List Row) := rs.map (fun a => str a.system.name)

theorem shapeFacts (ok : shape p) :
    p.supported.isEmpty = false ∧ p.supported.length ≤ Arrays.maxLength ∧
    p.other.length ≤ Arrays.maxLength ∧
    (p.other ≠ [] → p.scenario.style ≠ .mixed) := by
  rw [shape,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    Bool.not_eq_true',decide_eq_true_eq,decide_eq_true_eq] at ok
  refine ⟨ok.1.1.2,ok.1.2.1,ok.1.2.2,?_⟩
  intro present caseStyle
  have empty := ok.2
  rw [caseStyle] at empty
  cases h : p.other with
  | nil => exact present h
  | cons =>
    rw [h] at empty
    cases empty

theorem plain (ordinary : g.style ≠ .mixed) (r : Realm) (h : Heap S) (rs : List Row) :
    Here r h g rs (names rs) := by
  induction rs with
  | nil => exact .empty
  | cons a rs ih =>
    exact .more (by rw [Visible,ite_eq_right ordinary]) ih

inductive Additional (r : Realm) (w : World S) (rs : List Row) : World S → Option ObjectId → Prop where
  | none : rs = [] → Additional r w rs w none
  | some {j : ObjectId} {u : World S} :
    rs ≠ [] → Allocated r w (names rs) j u → Additional r w rs u (some j)

theorem additional (r : Realm) (w : World S) (small : rs.length ≤ Arrays.maxLength) :
    ∃ u j, Additional r w rs u j ∧ w.extendsHeap u := by
  by_cases empty : rs = []
  · exact ⟨w,none,.none empty,World.unchanged w⟩
  · have bound : (names rs).length ≤ Arrays.maxLength := by rw [names,List.length_map]; exact small
    obtain ⟨t,j,created⟩ := allocate r w bound
    exact ⟨t,some j,.some empty created,created.kept⟩

structure Source (r : Realm) (g : Scenario) (rs : List Row) (w t : World S)
    (vs : List Objects.Value) (j : ObjectId) : Prop where
  allocated : ∃ u, BuiltList r g w rs vs u ∧ Allocated r u vs j t
  loaded : Here r t.heap g rs vs
  stream : Dense t.heap j 0 vs
  kept : w.extendsHeap t

theorem source (r : Realm) (w : World S) (small : rs.length ≤ Arrays.maxLength)
    (ok : rs.all (checkRow g true)) : ∃ t vs j, Source r g rs w t vs j := by
  obtain ⟨vs,u,table,states,e⟩ := buildList r w ok
  have bound : vs.length ≤ Arrays.maxLength := by rw [states.length]; exact small
  obtain ⟨t,j,created⟩ := allocate r u bound
  exact ⟨t,vs,j,⟨u,table,created⟩,states.keep (fun _ _ n => (created.kept.2 _ _ n).1),
    created.dense,World.append e created.kept⟩

end JsProof.Test262.TemporalEraValidation
