import Test262AssignmentDescriptorRealm

/-!
The actual assignment and its ordinary write. Data replacement preserves flags.
An empty setter succeeds with the same property and heap, even in strict code.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AssignmentDescriptor
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State)
open CompoundAccess (constant require_eq)
open JsProof.Test262.Runtime (Lexeme)
open Objects.Compound.Property (Hooks)

def step (target : ObjectId) (strict : Bool) (rhs : Rhs) (h : World) :
    Option (V × World) := do
  let (.normal v,t) ← Objects.Assignment.run (action target strict rhs) h | none
  return (v,t)

abbrev Executed (target : ObjectId) (strict : Bool) (rhs : Rhs)
    (h : World) (v : V) (t : World) : Prop :=
  Objects.Assignment.Executes (action target strict rhs) h (.normal v,t)

variable {target : ObjectId} {strict : Bool} {rhs : Rhs} {h t before : World} {v : V}

theorem step_iff : step target strict rhs h = some (v,t) ↔
    Executed target strict rhs h v t := by
  unfold step Executed
  rw [← Objects.Assignment.run_iff]
  constructor
  · intro ok
    obtain ⟨⟨status,_⟩,run,result⟩ := unpack ok
    cases status <;> cases result
    exact run
  · intro run
    exact repack run rfl

theorem applied (ran : Executed target strict rhs h v t) :
    ∃ u result, rhs.value h = (v,u) ∧
      Set (call target) u target reduceKey v (.object target) u.nodes.length result ∧
      Objects.Compound.setResult strict result = (.normal (),t) := by
  obtain ⟨_,_,_,_,u,base,index,right,write⟩ := Objects.Assignment.Property.success.mp ran
  cases base
  cases index
  cases vr : rhs.value h with
  | mk value heap =>
    change some (.normal (rhs.value h).1,(rhs.value h).2) =
      some (Completion.normal v,u) at right
    rw [vr] at right
    cases right
    cases write with
    | normal box converted =>
      cases box
      cases converted with
      | normal key done =>
        cases key
        obtain ⟨_,sem,e⟩ := done
        exact ⟨_,_,rfl,sem,e⟩

variable {o : Object} {old : V} {e c : Bool}

theorem data_change (ran : Executed target strict rhs h v t) (eval : rhs.value h = (v,before))
    (node : before.node target = some o) (own : o.own reduceKey = some (.data old true e c)) :
    t = before.setNode target (o.put reduceKey (.data v true e c)) ∧
      ∃ p, t.node target = some p ∧ p.own reduceKey = some (.data v true e c) := by
  obtain ⟨_,_,eq,sem,done⟩ := applied ran
  cases eq.symm.trans eval
  have proof : Set (call target) before target reduceKey v (.object target) 1
      (.normal true,before.setNode target (o.put reduceKey (.data v true e c))) :=
    ⟨_,.own node own,.data (.replace node own)⟩
  rw [sem.deterministic proof] at done
  cases done
  exact ⟨rfl,_,Heap.node_setNode node _,Object.own_put ..⟩

theorem setter_change {g : Option ObjectId} {s : ObjectId}
    (ran : Executed target strict rhs h v t) (eval : rhs.value h = (v,before))
    (node : before.node target = some o)
    (own : o.own reduceKey = some (.accessor g (some s) e c))
    (empty : ObjectBox.functionResult before s = some .undef) :
    call target s (.object target) [v] before = (.normal .undef,before) ∧ t = before := by
  obtain ⟨_,_,eq,sem,done⟩ := applied ran
  cases eq.symm.trans eval
  have called : call target s (.object target) [v] before = (.normal .undef,before) := by
    rw [call,decide_eq_true (rfl : Value.object target = .object target),empty]
    rfl
  have proof : Set (call target) before target reduceKey v (.object target) 1
      (Outcome.map (fun _ => true) (call target s (.object target) [v] before)) :=
    ⟨_,.own node own,.setter⟩
  rw [sem.deterministic proof,called] at done
  cases done
  exact ⟨called,rfl⟩
end JsProof.Test262.AssignmentDescriptor
