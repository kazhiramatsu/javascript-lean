import FlowIntrinsicRead

/-!
Program entry is after declaration instantiation. Every initialized var
is an own writable, enumerable, non-configurable undefined data property.
Use an ordinary [[Set]], including for the optional alias of Script this.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntrinsicPlans
open Objects IntrinsicOwn
open GeneratorMeta (V key flag ascii)
open Flow (Runs)
variable {S A B : Type} {h t u : Heap S} {i j gl proto : ObjectId}
  {k : Key} {v x : V} {o : Object} {d : Descriptor} {b : Bool}
  {p : IntrinsicOwn.Program} {site : Address} {a : Assertion}
  {callable : ObjectId → Prop} {xs ys : List Assertion}
variable {sys : Machine S}

def put (gl : ObjectId) (k : Key) (v : V) : Code S Unit :=
  .action (fun h => do
    let (.normal true,t) ← Objects.set refuse h gl k v (.object gl) 1 | none
    return ((),t)) "failed to initialize an intrinsic Script variable"

theorem written (published : Published h t gl k v) : Runs sys (put gl k v) h () t := by
  rw [put,Runs.action_iff,Objects.set_iff.mp (published.writes refuse)]
  rfl

theorem put_iff (declared : HasSlot h gl k (slot .undef)) :
    Runs sys (put gl k v) h () t ↔ Published h t gl k v := by
  refine ⟨?_,written⟩
  intro ran
  obtain ⟨u,ok⟩ := publish declared v
  cases (deterministic ran (written ok)).2
  exact ok

def assignVar (gl : ObjectId) (k : Option Key) (v : V) : Code S Unit :=
  match k with
  | some key => put gl key v
  | none => .done ()

def Assigned (h t : Heap S) (gl : ObjectId) (opt : Option Key) (v : V) : Prop :=
  match opt with
  | none => t = h
  | some k => Published h t gl k v

theorem assignVar_iff {opt : Option Key}
    (fresh : ∀ k, opt = some k → HasSlot h gl k (slot .undef)) :
    Runs sys (assignVar gl opt v) h () t ↔ Assigned h t gl opt v := by
  cases opt with
  | none =>
    rw [assignVar,Runs.done_iff,and_iff_right rfl]
    exact eq_comm
  | some k => exact put_iff (fresh k rfl)

def alias (p : IntrinsicOwn.Program) (gl : ObjectId) : Code S Unit :=
  assignVar gl p.aliasKey (.object gl)

theorem alias_iff (vars : Declared p h gl) :
    Runs sys (alias p gl) h () t ↔ Aliased p h t gl := assignVar_iff vars.2

theorem alias_kept (sep : p.separate = true) (vars : Declared p h gl)
    (atSite : HasSlot h i p.site.key d) (ran : Runs sys (alias p gl) h () t) :
    Available p t gl ∧ HasSlot t gl p.localKey (slot .undef) ∧ HasSlot t i p.site.key d := by
  obtain ⟨_,aliases,kept⟩ := alias_binding sep vars atSite
  cases (deterministic ran ((alias_iff vars).mpr aliases)).2
  exact kept

theorem published_frame (declared : HasSlot h gl k (slot .undef))
    (ran : Trace (put gl k v) h () t) :
    t.extra = h.extra ∧ Reads t gl k v ∧
      (∀ j o, j ≠ gl → h.node j = some o → t.node j = some o) ∧
      ∀ i q d, q ≠ k → HasSlot h i q d → HasSlot t i q d := by
  have pub := (put_iff declared).mp (trace_iff.mp ran)
  exact ⟨pub.extra,pub.ready.read,fun _ _ => pub.frame,fun _ _ _ => pub.retained⟩

end JsProof.Test262.IntrinsicPlans
