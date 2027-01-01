import FlowAsyncElementsGetter

/-! Construct the argument array after selection, allocate a separate
    suspended generator and execute its first next through ClassFlow. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncElementsComposition
open Values Objects Classes Classes.ClassFlow
open Flow (Runs)

open Classes.PrivateGenerator (Table World materialize)
variable {h t u : Store}

variable {w after : World} {table : Table} {req : PrivateGenerator.Request}
  {v : Generators.Result}

def delegated (table : Table) (req : PrivateGenerator.Request) : ProgramStep Generators.Result :=
  fetch (fun h => bound h req.receiver) fun receiver =>
    (getMethod table receiver req.name).bind fun fn =>
    choose (Classes.lookup fn table.methods) fun capture =>
    (.action (fun h => materialize h req.items) "generator arguments" : ProgramStep ObjectId).bind
      fun _ =>
      .read fun args =>
        let (id,ready) := PrivateGenerator.start args capture.owner receiver req.items
        .write ready <| Flow.ObjectEffect.normal (resumeAt 1 id) .done

theorem executed_back (ok : req.Executed w v after) :
    req.invoke w = some (v,after) := by
  obtain ⟨arr,it,ready,launched,ran,_,_,table⟩ := ok
  obtain ⟨receiver,fn,capture,args,base,selected,hit,mat,_,_,_,start,_⟩ := launched
  unfold PrivateGenerator.Request.invoke
  apply following base
  apply following (selected_back selected)
  apply following hit
  apply following mat
  dsimp only
  rw [start]
  apply following ran
  cases after
  dsimp only at table
  subst_vars
  rfl

theorem delegated_exact :
    Runs machine (delegated table req) h v t ↔
      req.invoke ⟨table,h⟩ = some (v,⟨table,t⟩) := by
  rw [delegated,fetch,Runs.read_iff,choose_iff]
  constructor
  · rintro ⟨receiver,found,rest⟩
    obtain ⟨fn,_,get,tail⟩ := Runs.bind_iff.mp rest
    obtain ⟨selected,rfl⟩ := getter_iff.mp get
    obtain ⟨capture,hit,action⟩ := choose_iff.mp tail
    obtain ⟨arr,args,mat,go⟩ := Runs.bind_iff.mp action
    rw [Runs.read_iff,Runs.write_iff,Flow.ObjectEffect.normal_iff] at go
    obtain ⟨x,after,ran,last⟩ := go
    cases last
    unfold PrivateGenerator.Request.invoke
    apply following found
    apply following (selected_back selected)
    apply following hit
    apply following (Runs.action_iff.mp mat)
    exact following ((resume_at _ _).mp ran) rfl
  · intro run
    obtain ⟨arr,it,ready,launched,ran,_⟩ := PrivateGenerator.Request.executed run
    obtain ⟨receiver,fn,capture,args,base,selected,hit,mat,_,_,_,start,_⟩ := launched
    refine ⟨receiver,base,Runs.bind_iff.mpr
      ⟨fn,h,getter_iff.mpr ⟨selected,rfl⟩,choose_iff.mpr
        ⟨capture,hit,Runs.bind_iff.mpr ⟨arr,args,Runs.action_iff.mpr mat,?_⟩⟩⟩⟩
    rw [Runs.read_iff,start,Runs.write_iff]
    exact Flow.ObjectEffect.normal_iff.mpr ⟨v,t,(resume_at _ _).mpr ran,.done⟩

theorem delegated_iff :
    Runs machine (delegated table req) h v t ↔ req.Executed ⟨table,h⟩ v ⟨table,t⟩ :=
  delegated_exact.trans ⟨PrivateGenerator.Request.executed,executed_back⟩

end JsProof.Test262.AsyncElementsComposition
