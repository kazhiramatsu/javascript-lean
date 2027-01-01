import FlowDeleteOperator
import FlowObjectAccept
import Test262DeleteOrdinary

/-!
Capture the assignment target before attempting deletion. The reference
operand is a request, so a direct result, a stored result and an expected
exception use the very same implementation. A with environment extends
the selected scope only for the nested operation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.DeleteComposition.Ordinary
open Objects DeleteOrdinary
open ObjectBox (World)
open AssignmentVariable (global scope ctx)
open Objects.Compound.Env (Record)
open Flow.Effect (Implements)
open Flow.ObjectEffect (lift next atomic chain normal normal_iff require require_iff inspect inspect_iff)
open GeneratorMeta (flag)

abbrev Request := Bool × List Record × Ref
abbrev Reply := Objects.Completion Bool
abbrev Code := Flow.Plan World Request Reply

def resolve (strict : Bool) (env : List Record) : Ref → Code (Objects.Completion (Deletion.Operand Record))
  | .name x =>
    if strict then .blocked "strict unqualified delete"
    else
      let c := ctx false x
      next (lift (fun h => Compound.Env.resolve c h env)) fun
        | none => .done (.normal (.unresolvable c.name))
        | some r => .done (.normal (.binding r c.name))
  | .member x k => computed (lift (AssignmentVariable.read strict x)) (lift (CompoundAccess.constant k))

theorem resolve_exact {sys : Flow.System World Request Reply} (strict : Bool)
    (env : List Record) (ref : Ref) :
    Implements sys (resolve strict env ref) (ref.evaluate strict env) := by
  cases ref with
  | name x =>
    cases strict with
    | true => exact Implements.blocked _
    | false =>
      rw [resolve,Ref.evaluate,ite_eq_right (by decide : ¬ false = true)]
      unfold binding
      apply chain (atomic _)
      intro owner
      cases owner <;> exact Implements.done _
  | member => exact computed_exact (atomic _) (atomic _)

def expand : Request → Code Reply
  | (strict,env,ref) => operator hooks strict (resolve strict env ref)

variable {strict : Bool} {env : List Record} {h t u : World} {r : Reply} {ref : Ref}

theorem deleted_iff :
    Flow.Runs (Flow.plain expand) (.send (strict,env,ref)) h r t ↔ ref.Deleted strict env h (r,t) := by
  rw [Flow.Runs.send_iff]
  exact ⟨fun ok => (operator_iff (resolve_exact _ _ _)).mp ok.2,
    fun ok => ⟨trivial,(operator_iff (resolve_exact _ _ _)).mpr ok⟩⟩

def store (strict : Bool) (env : List Record) (ref : Ref) : Code Unit :=
  let target := ctx strict "d"
  normal (lift (fun h => Compound.Env.resolve target h env)) fun owner =>
    normal (.send (strict,env,ref)) fun result =>
      normal (lift (fun h => Objects.Assignment.Env.write target global h owner (flag result)))
        fun _ => .done ()

theorem stored_iff :
    Flow.Runs (Flow.plain expand) (store strict env ref) h () t ↔ Stored strict env ref h t := by
  unfold store
  dsimp only
  rw [normal_iff]
  constructor
  · rintro ⟨owner,first,found,tail⟩
    obtain ⟨result,second,deleted,write⟩ := normal_iff.mp tail
    obtain ⟨⟨⟩,_,ran,done⟩ := normal_iff.mp write
    cases done
    exact ⟨owner,first,result,second,Compound.Env.resolve_iff.mp (Flow.Runs.action_iff.mp found),
      deleted_iff.mp deleted,Flow.Runs.action_iff.mp ran⟩
  · rintro ⟨owner,first,result,second,found,deleted,write⟩
    exact ⟨owner,first,Flow.Runs.action_iff.mpr (Compound.Env.resolve_iff.mpr found),
      normal_iff.mpr ⟨result,second,deleted_iff.mpr deleted,normal_iff.mpr
        ⟨(),t,Flow.Runs.action_iff.mpr write,.done⟩⟩⟩

def place (strict : Bool) (ref : Ref) : Placement → Code Unit
  | .direct expected =>
    normal (.send (strict,scope,ref)) fun result => require (decide (flag result = expected))
  | .store => store strict scope ref
  | .eval =>
    (inspect fun h => decide (readGlobal strict h "eval" =
      some (.object CompoundEnv.initial.nodes.length))).bind fun _ => store strict scope ref
  | .within => .read fun h =>
    if strict then .blocked "strict with" else
      match readGlobal strict h "o" with
      | some (.object id) => store false (.object id true::scope) ref
      | _ => .blocked "missing with object"
  | .throws reference =>
    (Flow.Plan.send (strict,scope,ref)).bind fun exit => inspect fun t => caught reference t exit

theorem placed_iff {p : Placement} :
    Flow.Runs (Flow.plain expand) (place strict ref p) h () t ↔ p.Observed strict ref h t := by
  cases p with
  | store => exact stored_iff
  | direct expected =>
    rw [place,normal_iff,Placement.Observed]
    constructor
    · rintro ⟨v,u,ran,ok⟩
      obtain ⟨same,rfl⟩ := require_iff.mp ok
      exact ⟨v,deleted_iff.mp ran,of_decide_eq_true same⟩
    · rintro ⟨v,ran,same⟩
      exact ⟨v,_,deleted_iff.mpr ran,require_iff.mpr ⟨decide_eq_true same,rfl⟩⟩
  | eval =>
    rw [place,Flow.Runs.bind_iff,Placement.Observed]
    constructor
    · rintro ⟨⟨⟩,_,checked,ran⟩
      obtain ⟨same,rfl⟩ := inspect_iff.mp checked
      exact ⟨of_decide_eq_true same,stored_iff.mp ran⟩
    · rintro ⟨ok,ran⟩
      exact ⟨(),_,inspect_iff.mpr ⟨decide_eq_true ok,rfl⟩,stored_iff.mpr ran⟩
  | within =>
    rw [place,Flow.Runs.read_iff,Placement.Observed]
    cases strict with
    | true => exact ⟨fun bad => (by cases bad),fun ⟨bad,_⟩ => by cases bad⟩
    | false =>
      constructor
      · intro ok
        rw [ite_eq_right (by decide : ¬ false = true)] at ok
        split at ok
        · rename_i id found; exact ⟨rfl,id,found,stored_iff.mp ok⟩
        · cases ok
      · rintro ⟨_,id,found,ok⟩; rw [found]; exact stored_iff.mpr ok
  | throws reference =>
    rw [place,Flow.Runs.bind_iff,Placement.Observed]
    constructor
    · rintro ⟨exit,_,ran,checked⟩
      obtain ⟨ok,rfl⟩ := inspect_iff.mp checked
      exact ⟨exit,deleted_iff.mp ran,ok⟩
    · rintro ⟨exit,ran,checked⟩
      exact ⟨exit,_,deleted_iff.mpr ran,inspect_iff.mpr ⟨checked,rfl⟩⟩

end JsProof.Test262.DeleteComposition.Ordinary
