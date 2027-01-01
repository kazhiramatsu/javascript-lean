import FlowTemporalParametersScript

/-!
The post-state contains an optional array followed by the constructed
objects in source order. Each field assertion still refers to the same
payload at its own address after later rows have run. Named results
remain bound to that address.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalParametersComposition
open Objects Objects.Temporal TemporalParameters
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalHelpers (Helper)
open TemporalInvalid (Realm)
open TemporalTypes (TypeErrorInfo)
open TemporalNewRequired (Home)
open TemporalRelations (Pending)
open TopLevel (Goal Env)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff deterministic)
open TemporalInvalidComposition (test_step read_step)
open Flow (Runs)
variable {S A B : Type} {sys : Machine S} {w u t : World S} {e b c : Env} {s : Seed}
  {g : Goal} {h : Helper} {r : Realm} {err : TypeErrorInfo} {strict : Bool}
  {v : Payload} {i j : ObjectId} {x : Row} {k : Key} {ks : List Key} {a : V} {vs : List V}
  {xs ys : List Row} {p : TemporalParameters.Program} {global : Object} {terms : Terms}


def overhead : Seed → Nat
  | .array .. => 1
  | _ => 0

theorem seed_count (made : Prepare g r e w s b t) :
    t.heap.nodes.length = w.heap.nodes.length + overhead s := by
  cases made with
  | empty | scalar => rfl
  | array literal _ =>
    obtain ⟨o,_,_,rfl⟩ := literal
    simp only [World.push,Heap.allocate,List.length_append,List.length_singleton,overhead]

theorem cardinality (run : Trace (program strict r p global) w c t) :
    t.heap.nodes.length = w.heap.nodes.length + overhead p.seed + p.rows.length := by
  have done := finished_iff.mp (TemporalWorld.trace_iff.mp run)
  obtain ⟨e,b,u,_,init,ran⟩ := done.steps
  rw [(frame ran).2.2.2,seed_count init.setup]

theorem at_row (run : Trace (program strict r p global) w c t)
    (split : p.rows = xs ++ x :: ys) :
    let addr := w.heap.nodes.length + overhead p.seed + xs.length
    ∃ v, (constructor p.helper p.seed x).evaluate = some v ∧ t.internal addr = some v ∧
      t.heap.node addr = some {prototype := some (r.prototype p.family)} ∧
      Matched p.helper (expected p.seed x) v x.referenceYear ∧
      (∀ name, x.binding = some name → Bound c (key name) (.object addr)) := by
  have done := finished_iff.mp (TemporalWorld.trace_iff.mp run)
  obtain ⟨base,start,init,_,prepared,ran⟩ := done.steps
  rw [split] at ran
  obtain ⟨before,mid,left,rest⟩ := append_runs.mp
    ((rows_iff (sys:=TemporalWorld.system)).mpr ran)
  obtain ⟨after,next,step,more⟩ := Runs.bind_iff.mp rest
  obtain ⟨idx,val,made,_,observed⟩ := (row_iff.mp step).performed
  have addr : idx = w.heap.nodes.length + overhead p.seed + xs.length := by
    rw [(next_index made).1,(frame (rows_iff.mp left)).2.2.2,seed_count prepared.setup]
  have last := frame (rows_iff.mp more)
  obtain ⟨node,slot⟩ := last.2.2.1.2 idx _ made.created.2.2.1
  dsimp only
  rw [← addr]
  refine ⟨val,(actual made).1,slot.trans observed.slot,node,observed.observation,?_⟩
  intro name named
  rw [(next_index made).1]
  exact last.2.1 _ _ (read_result named (TemporalWorld.trace_iff.mpr step)).1

theorem unique (one : Executed strict r p global w u) (two : Executed strict r p global w t) :
    u = t := by
  obtain ⟨_,a⟩ := executed_iff.mpr one
  obtain ⟨_,b⟩ := executed_iff.mpr two
  exact (TemporalWorld.unique a b).2

end JsProof.Test262.TemporalParametersComposition
