import FlowTemporalParametersRow

/-!
Rows compose over the actual environment and heap. A successful prefix
can be resumed at its VM result and every successful sequence preserves
the original names while appending exactly one instance per row.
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


def rows (strict : Bool) (r : Realm) (h : Helper) (s : Seed) :
    Env → List Row → Code S Env
  | e, [] => .done e
  | e, x :: xs => (row strict r h s x e).bind fun b => rows strict r h s b xs

theorem rows_iff : Runs sys (rows strict r h s e xs) w b t ↔ RanAll strict r h s e w xs b t := by
  induction xs generalizing w e with
  | nil => exact ⟨(fun h => by cases h; exact .nil),fun h => by cases h; exact .done⟩
  | cons x xs ih =>
    rw [rows,Runs.bind_iff]
    constructor
    · exact fun ⟨_,_,step,tail⟩ => .cons (row_iff.mp step) (ih.mp tail)
    · intro h
      cases h with
      | cons step tail => exact ⟨_,_,row_iff.mpr step,ih.mpr tail⟩

theorem append_runs :
    Runs sys (rows strict r h s e (xs ++ ys)) w c t ↔
    ∃ b u, Runs sys (rows strict r h s e xs) w b u ∧ Runs sys (rows strict r h s b ys) u c t := by
  induction xs generalizing w e with
  | nil =>
    constructor
    · exact fun ok => ⟨_,_,.done,ok⟩
    · rintro ⟨_,_,empty,tail⟩
      cases empty
      exact tail
  | cons x xs ih =>
    rw [List.cons_append,rows,Runs.bind_iff]
    constructor
    · rintro ⟨_,_,step,tail⟩
      obtain ⟨b,u,mid,after⟩ := ih.mp tail
      exact ⟨b,u,Runs.bind_iff.mpr ⟨_,_,step,mid⟩,after⟩
    · rintro ⟨b,u,prior,after⟩
      obtain ⟨_,_,step,mid⟩ := Runs.bind_iff.mp prior
      exact ⟨_,_,step,ih.mpr ⟨b,u,mid,after⟩⟩

theorem append :
    Trace (rows strict r h s e (xs ++ ys)) w c t ↔
    ∃ b u, Trace (rows strict r h s e xs) w b u ∧ Trace (rows strict r h s b ys) u c t := by
  rw [TemporalWorld.trace_iff,append_runs]
  exact exists_congr fun _ => exists_congr fun _ =>
    and_congr TemporalWorld.trace_iff.symm TemporalWorld.trace_iff.symm

theorem frame (ok : RanAll strict r h s e w xs b t) :
    b.target = e.target ∧ Keeps e b ∧ w.extendsHeap t ∧
    t.heap.nodes.length = w.heap.nodes.length + xs.length := by
  induction ok with
  | nil => exact ⟨rfl,(fun _ _ seen => seen),World.unchanged _,rfl⟩
  | cons first _ ih =>
    refine ⟨ih.1.trans first.global,fun k a seen => ih.2.1 k a (first.prior k a seen),
      World.append first.frame ih.2.2.1,?_⟩
    rw [ih.2.2.2,(row_growth first).1,Nat.add_right_comm,List.length_cons,Nat.add_assoc]

theorem retain (run : Trace (rows strict r h s e xs) w b t) (seed : Ready e w s) :
    Ready b t s ∧ b.target = e.target ∧ w.extendsHeap t ∧
    t.heap.nodes.length = w.heap.nodes.length + xs.length := by
  obtain ⟨target,prior,ext,count⟩ := frame (rows_iff.mp (TemporalWorld.trace_iff.mp run))
  exact ⟨seed.later prior ext,target,ext,count⟩

end JsProof.Test262.TemporalParametersComposition
