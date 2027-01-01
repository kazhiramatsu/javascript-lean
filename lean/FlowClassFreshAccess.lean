import FlowClassFreshWorld

/-!
Resolve a private name lexically, independently of the dynamic base
and the argument selected by a rebound call. A failed brand test never
restarts resolution in an enclosing environment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.FreshFlow
open Values Objects Fresh
open Flow (Runs)
open Flow.Effect (Implements)
open ClassFlow (ProgramStep)

variable {enter : Handler} {s t : World} {a : Access} {ctx : Context}
  {receiver : ObjectId} {args : List V} {request : Request} {status : Objects.Completion V}

def prepare (a : Access) (ctx : Context) (receiver : ObjectId) (args : List V) : Task Request :=
  .read fun _ =>
  choose (PrivateScope.resolve a.label ctx.env) fun binding =>
  choose (a.base.eval receiver ctx.captured args) fun base =>
  choose (a.op.eval args) fun op => .done ⟨⟨base,binding.owner,a.label⟩,op⟩

theorem prepared_iff :
    Prepared a ctx receiver args request ↔ a.prepare ctx receiver args = some request := by
  refine ⟨?_,prepared⟩
  rintro ⟨binding,found,owner,label,base,op⟩
  rw [Access.prepare,PrivateScope.resolves_iff.mpr found,base,op]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [← owner,← label]
  rfl

theorem prepare_iff :
    Runs (system enter) (prepare a ctx receiver args) s request t ↔
      Prepared a ctx receiver args request ∧ s = t := by
  rw [prepare,Runs.read_iff,choose_iff]
  constructor
  · rintro ⟨_,name,rest⟩
    obtain ⟨_,base,tail⟩ := choose_iff.mp rest
    obtain ⟨_,op,done⟩ := choose_iff.mp tail
    cases done
    exact ⟨⟨_,PrivateScope.resolves_iff.mp name,rfl,rfl,base,op⟩,rfl⟩
  · rintro ⟨⟨_,name,owner,label,base,op⟩,rfl⟩
    refine ⟨_,PrivateScope.resolves_iff.mpr name,choose_iff.mpr
      ⟨_,base,choose_iff.mpr ⟨_,op,?_⟩⟩⟩
    rw [← owner,← label]
    exact .done

def access (a : Access) (ctx : Context) (receiver : ObjectId) (args : List V) :
    Task (Objects.Completion V) :=
  (prepare a ctx receiver args).bind fun req =>
  (scopedCall (execute req)).bind fun out =>
    .done (out.map fun v => if a.returns then v else .undef)

theorem access_iff :
    Runs (system enter) (access a ctx receiver args) s status t ↔
      Executed a ctx receiver args s (status,t) := by
  rw [access,Runs.bind_iff]
  constructor
  · rintro ⟨req,_,ready,rest⟩
    obtain ⟨ok,rfl⟩ := prepare_iff.mp ready
    obtain ⟨_,_,op,done⟩ := Runs.bind_iff.mp rest
    cases done
    obtain ⟨_,ran,rfl⟩ := scoped_iff.mp op
    exact ⟨req,_,_,ok,(execute_iff req _).mp ran,rfl⟩
  · rintro ⟨req,_,_,ready,ran,eq⟩
    cases eq
    exact ⟨req,_,prepare_iff.mpr ⟨ready,rfl⟩,Runs.bind_iff.mpr
      ⟨_,_,scoped_iff.mpr ⟨_,(execute_iff req _).mpr ran,rfl⟩,.done⟩⟩

theorem invoke_access (a : Access) (ctx : Context) (receiver : ObjectId) (args : List V) :
    Implements (system enter) (access a ctx receiver args) (a.invoke ctx receiver args) := by
  intro w out t
  rw [access_iff]
  refine ⟨?_,executed⟩
  rintro ⟨_,_,_,ready,run,eq⟩
  cases eq
  rw [Access.invoke,prepared_iff.mp ready]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [run]; rfl

theorem wrong_brand (name : Prepared a ctx receiver args request)
    (missing : findSlot s.heap request.address = none) :
    Runs (system enter) (access a ctx receiver args) s .typeError s :=
  (invoke_access _ _ _ _).mpr (brand_error (prepared_iff.mp name) missing)

end JsProof.Test262.Classes.FreshFlow
