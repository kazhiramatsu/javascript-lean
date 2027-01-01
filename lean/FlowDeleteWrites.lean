import FlowDeleteExpression

/-!
An assignment containing a delete first captures the binding or member
reference. The right-hand expression can change the selected object or
binding before PutValue. The caught form checks both the failed lookup
and its actual exception prototype in the final heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.DeleteComposition.Script
open Objects DeleteScript
open ObjectBox (World)
open GeneratorMeta (V flag key)
open AssignmentVariable (Target ctx global scope)
open Flow.ObjectEffect (normal normal_iff lift inspect inspect_iff require require_iff)

def write (strict : Bool) (target : Target) (e : DeleteScript.Expr) : Code Unit :=
  match target with
  | .binding x =>
    normal (lift (fun h => Compound.Env.resolve (ctx strict x) h scope)) fun ref =>
      (result strict e).bind fun v =>
        normal (lift (fun h => Assignment.Env.write (ctx strict x) global h ref v))
          (fun _ => .done ())
  | .member x k =>
    normal (lift (AssignmentVariable.receiver strict x)) fun base =>
      (result strict e).bind fun v =>
        normal (lift (fun h => Assignment.Property.write CompoundAccess.plain strict h (base,k) v))
          (fun _ => .done ())

variable {sys : System} {strict : Bool} {target : Target} {e : DeleteScript.Expr}
  {h t u : World} {x : String} {v : V}

theorem written_iff : Flow.Runs sys (write strict target e) h () t ↔
    Written strict target e h t := by
  cases target with
  | binding name =>
    rw [write,normal_iff]
    constructor
    · rintro ⟨ref,first,found,tail⟩
      obtain ⟨got,next,ran,put⟩ := Flow.Runs.bind_iff.mp tail
      obtain ⟨⟨⟩,_,stored,done⟩ := normal_iff.mp put
      cases done
      exact ⟨got,first,next,.binding (Compound.Env.resolve_iff.mp (Flow.Runs.action_iff.mp found))
        (Flow.Runs.action_iff.mp stored),(result_exact _ _).mp ran⟩
    · rintro ⟨got,first,next,link,ran⟩
      cases link with
      | binding found stored =>
        exact ⟨_,_,Flow.Runs.action_iff.mpr (Compound.Env.resolve_iff.mpr found),
          Flow.Runs.bind_iff.mpr ⟨got,next,(result_exact _ _).mpr ran,
          normal_iff.mpr ⟨_,_,Flow.Runs.action_iff.mpr stored,.done⟩⟩⟩
  | member name k =>
    rw [write,normal_iff]
    constructor
    · rintro ⟨base,first,found,tail⟩
      obtain ⟨got,next,ran,put⟩ := Flow.Runs.bind_iff.mp tail
      obtain ⟨⟨⟩,_,stored,done⟩ := normal_iff.mp put
      cases done
      exact ⟨got,first,next,.member (Flow.Runs.action_iff.mp found)
        (Assignment.Property.write_iff.mp (Flow.Runs.action_iff.mp stored)),(result_exact _ _).mp ran⟩
    · rintro ⟨got,first,next,link,ran⟩
      cases link with
      | member found stored =>
        exact ⟨_,_,Flow.Runs.action_iff.mpr found,Flow.Runs.bind_iff.mpr
          ⟨got,next,(result_exact _ _).mpr ran,normal_iff.mpr
          ⟨_,_,Flow.Runs.action_iff.mpr (Assignment.Property.write_iff.mpr stored),.done⟩⟩⟩

def prototype (id : ObjectId) : Code Unit :=
  .read fun h =>
    match h.node id, ObjectBox.read h CompoundEnv.ctor (key "prototype") with
    | some obj, some (.object proto) => require (decide (obj.prototype = some proto))
    | _, _ => .blocked "missing exception prototype"

theorem prototype_iff {id : ObjectId} :
    Flow.Runs sys (prototype id) h () t ↔
      ∃ obj proto, h.node id = some obj ∧
        ObjectBox.read h CompoundEnv.ctor (key "prototype") = some (.object proto) ∧
        obj.prototype = some proto ∧ h = t := by
  rw [prototype,Flow.Runs.read_iff]
  constructor
  · intro ran
    split at ran
    · rename_i obj proto node found
      obtain ⟨eq,same⟩ := require_iff.mp ran
      exact ⟨_,_,node,found,of_decide_eq_true eq,same⟩
    · cases ran
  · rintro ⟨obj,proto,node,found,eq,rfl⟩
    rw [node,found]
    exact require_iff.mpr ⟨decide_eq_true eq,rfl⟩

def catchRead (strict : Bool) (x : String) : Code Unit :=
  (lift (AssignmentVariable.read strict x)).bind fun
    | .throwValue (.object id) => prototype id
    | _ => .blocked "expected a ReferenceError object"

def caught (strict : Bool) (x : String) (v : V) : Code Unit :=
  (write strict (.binding x) (.literal v)).bind fun _ =>
    (result strict (.remove (.name x))).bind fun b =>
      if b = flag true then catchRead strict x else .blocked "binding retained"

theorem caught_iff :
    Flow.Runs sys (caught strict x v) h () t ↔ Caught strict x v h t := by
  rw [caught,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟩,first,set,tail⟩
    obtain ⟨b,next,del,seen⟩ := Flow.Runs.bind_iff.mp tail
    split at seen
    · rename_i yes
      subst b
      rw [catchRead,Flow.Runs.bind_iff] at seen
      obtain ⟨status,_,read,test⟩ := seen
      cases status with
      | normal | typeError => cases test
      | throwValue err =>
        cases err with
        | symbol | primitive => cases test
        | object id =>
          obtain ⟨obj,proto,node,found,eq,rfl⟩ := prototype_iff.mp test
          exact ⟨first,next,id,obj,proto,written_iff.mp set,removed_iff.mp del,
            Flow.Runs.action_iff.mp read,node,found,eq⟩
    · cases seen
  · rintro ⟨first,next,id,obj,proto,set,del,read,node,found,eq⟩
    refine ⟨(),_,written_iff.mpr set,Flow.Runs.bind_iff.mpr ⟨_,_,removed_iff.mpr del,?_⟩⟩
    rw [ite_eq_left rfl,catchRead]
    exact Flow.Runs.bind_iff.mpr ⟨_,_,Flow.Runs.action_iff.mpr read,
      prototype_iff.mpr ⟨_,_,node,found,eq,rfl⟩⟩

end JsProof.Test262.DeleteComposition.Script
