import FlowTemporalParametersSeed

/-!
Spread follows the ordinary array walk, including the last length read.
The elements are compared with the declared atoms on the live heap.
An undefined name, a missing element or a wrong value blocks the walk.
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


def collect (i : ObjectId) (vs : List V) : Code S Unit :=
  TemporalWalk.walk (fun _ => .done ()) i vs.length 0 vs

theorem walk_stable {pos n : Nat}
    (h : TemporalTypes.Walk (fun _ p q => p = q) i n w pos vs t) : w = t := by
  induction h with
  | done => rfl
  | more _ _ _ same _ ih => exact same.trans ih

theorem collect_iff :
    Runs sys (collect i vs) w () t ↔
      TemporalTypes.Walk (fun _ p q => p = q) i vs.length w 0 vs w ∧ w = t := by
  unfold collect
  refine (TemporalWalk.walk_iff (rel:=fun _ p q => p = q) ?_ ?_ (World.unchanged w)).trans ?_
  · intro _ u t _
    rw [Runs.done_iff,and_iff_right rfl]
  · intro _ u t eq
    cases eq
    exact World.unchanged _
  · constructor
    · intro ok
      cases walk_stable ok
      exact ⟨ok,rfl⟩
    · rintro ⟨ok,rfl⟩
      exact ok

def use (g : Goal) (e : Env) : Seed → Code S (List V)
  | .empty => .blocked "no parameter binding"
  | .scalar name x =>
    (pick (e.read g (key name))).bind fun value =>
      seq (ensure (decide (value = x.raw))) (.done [value])
  | .array name xs =>
    (pick (e.read g (key name))).bind fun value =>
      match value with
      | .object i => seq (collect i (xs.map Atom.raw)) (.done (xs.map Atom.raw))
      | _ => .blocked "parameter spread is not an array"

theorem use_iff :
    Runs sys (use g e s) w vs t ↔ Use g e w s vs ∧ w = t := by
  cases s with
  | empty =>
    exact ⟨(fun bad => by cases bad),fun ⟨bad,_⟩ => by cases bad⟩
  | scalar name x =>
    rw [use,inspected_step pick_iff]
    constructor
    · rintro ⟨value,got,run⟩
      rw [test_step,decide_eq_true_eq] at run
      obtain ⟨rfl,done⟩ := run
      cases done
      exact ⟨.scalar got,rfl⟩
    · rintro ⟨ok,rfl⟩
      cases ok with
      | scalar got => exact ⟨_,got,test_step.mpr ⟨decide_eq_true rfl,.done⟩⟩
  | array name xs =>
    rw [use,inspected_step pick_iff]
    constructor
    · rintro ⟨value,got,run⟩
      cases value with
      | primitive | symbol => cases run
      | object i =>
        obtain ⟨mid,walk,done⟩ := seq_iff.mp run
        obtain ⟨steps,rfl⟩ := collect_iff.mp walk
        cases done
        exact ⟨.spread got steps,rfl⟩
    · rintro ⟨ok,rfl⟩
      cases ok with
      | spread got steps => exact ⟨_,got,seq_iff.mpr ⟨_,collect_iff.mpr ⟨steps,rfl⟩,.done⟩⟩

end JsProof.Test262.TemporalParametersComposition
