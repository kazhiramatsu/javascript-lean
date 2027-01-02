import JModelJSONSeries
import JModelJSONSourceRun
import Test262JSONSourceContainer

/-!
Retain all heap links in the captured source table, the translated call
and post-call path tests. Each edge is a one-hop Get with the real
receiver. The last heap of one call supplies the graph of the next.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.JSONSourceContainerFile
open Test262 JSONSourceContainer Objects
open GeneratorMeta (V Store)
open JSONSourceClaim (Follows Saw)
open AsyncMachine (Ends)

def get (i : ObjectId) (k : Key) (getter : Calls Nat) :
    Flow.Linear.Code JSONContext.State (Objects.Completion V) :=
  .action (fun h => Objects.get getter h i k (.object i) 1) "unresolved JSON field"

inductive Path (s : JSONContext.State) : V → List Key → V → Prop where
  | here : Path s v [] v
  | read (getters : ∀ calls, Ends (get i k calls) s (.normal v) s)
      (rest : Path s v more last) : Path s (.object i) (k::more) last

theorem path {s x ks y} : Path s x ks y ↔ Follows s x ks y := by
  constructor
  · intro h
    induction h with
    | here => exact .here
    | read g _ rest => exact .field (fun c => get_iff.mpr (ImmutableMachine.action.mp (g c))) rest
  · intro h
    induction h with
    | here => exact .here
    | field g _ rest => exact .read (fun c => ImmutableMachine.action.mpr (get_iff.mp (g c))) rest

def Run (q : JSONSourceContainer.Query) (live next : Store) :=
  ∃ root h f s,
    JSONSourceRun.Run live q.source root h f (JSONContext.world q.expected h) 0 (.normal root,s) ∧
    JSONContext.Checked q.expected h ∧ next.nodes = s.nodes ∧
    ∀ test ∈ q.checks, ∃ v, Path s root test.path v ∧ Saw s v test.want

theorem run {q h t} : Run q h t ↔ Ran q h t := by
  refine exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => ?_
  rw [← JSONSourceRun.run]
  exact and_congr .rfl (and_congr .rfl (and_congr .rfl
    (forall_congr' fun _ => forall_congr' fun _ => exists_congr fun _ => and_congr path .rfl)))

theorem sequence {h xs} : JSONSeries.Covered Run h xs ↔ Sequence h xs := by
  apply JSONSeries.bridge run (fun _ => .nil) Sequence.cons
  intro h q tail ok
  cases ok with
  | cons one rest => exact ⟨_,one,rest⟩

theorem file {W Q R : Type} (sys : Flow.System W Q R) (s : W) {strict : Bool} {src : String} :
    JSONSourceContainer.Pass strict src ↔ Accepted sys s JSONSourceContainer.lexAll JSONSourceContainer.parse strict src (JSONSeries.Covered Run ModuleJSON.Data.initial) := by
  rw [accepted_iff]
  exact ⟨fun ⟨ts,q,l,r,d⟩ => ⟨ts,q,l,r,sequence.mpr d⟩,
    fun ⟨ts,q,l,r,d⟩ => ⟨ts,q,l,r,sequence.mp d⟩⟩

end JsProof.JSCert.Registered.JSONSourceContainerFile
