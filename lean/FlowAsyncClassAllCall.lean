import FlowAsyncClassAllLayout

/-! Each call resolves the receiver and checks its private brand. The
    generator path then allocates a fresh singleton array and activation,
    and enters that activation without fetching an element yet. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncClassAllComposition
open Values Classes
open Classes.PrivateGenerator (Table)
open AsyncClassAll (Flavor Argument Work Batch Ledger Machine)
open Flow (Runs)

open Objects Classes.ClassFlow
open AsyncElementsComposition (At require getMethod getter_iff selected_back following)
open Classes.PrivateGenerator (materialize)
variable {kind : Flavor} {table : Table} {h t : Store} {call : AsyncClassAll.Call}

def direct (table : Table) (receiver : ObjectId) (name : String) : ProgramStep ObjectId :=
  choose (nameKey name) fun key =>
    fetch (fun h => h.node receiver) fun o =>
      choose (AsyncElements.functionAt (o.own key)) fun id =>
        choose (Classes.lookup id table.getters) fun capture =>
          fetch (fun h => findSlot h ⟨receiver,capture.owner,capture.label⟩) fun
            | .method fn =>
              require (Classes.lookup fn table.methods == some capture) (.done fn)
            | _ => .blocked "expected private method"

theorem direct_iff {receiver fn : ObjectId} {name : String} :
    Runs machine (direct table receiver name) h fn t ↔
      AsyncClassAll.direct ⟨table,h⟩ receiver name = some fn ∧ t = h := by
  rw [direct,choose_iff]
  constructor
  · rintro ⟨key,k,run⟩
    obtain ⟨o,node,more⟩ := choose_iff.mp (Runs.read_iff.mp run)
    obtain ⟨id,desc,tail⟩ := choose_iff.mp more
    obtain ⟨capture,got,tail⟩ := choose_iff.mp tail
    obtain ⟨slot,found,last⟩ := choose_iff.mp (Runs.read_iff.mp tail)
    cases slot with
    | method m =>
      dsimp only at last
      rw [require] at last
      split at last
      next ok =>
        cases last
        refine ⟨?_,rfl⟩
        unfold AsyncClassAll.direct
        apply following k
        apply following node
        apply following desc
        apply following got
        apply following found
        exact following (show guard _ = some () from by rw [guard,ite_eq_left ok]; rfl) rfl
      · cases last
    | _ => cases last
  · rintro ⟨action,rfl⟩
    obtain ⟨key,id,capture,o,label,node,own,_,got,code,slot⟩ := AsyncClassAll.direct_sound action
    have desc : AsyncElements.functionAt (o.own key) = some id := by rw [own]; rfl
    refine ⟨key,label,.read (choose_iff.mpr ⟨o,node,choose_iff.mpr
      ⟨_,desc,choose_iff.mpr ⟨_,got,.read (choose_iff.mpr ⟨_,slot,?_⟩)⟩⟩⟩)⟩
    dsimp only
    rw [require,ite_eq_left (beq_iff_eq.mpr code)]
    exact .done

def issue (kind : Flavor) (table : Table) (call : AsyncClassAll.Call) : ProgramStep Argument :=
  fetch (fun h => bound h "C") fun receiver =>
    match kind with
    | .method => (direct table receiver call.name).bind fun _ => .done (.simple call.argument)
    | .generator =>
      (getMethod table receiver call.name).bind fun fn =>
      choose (Classes.lookup fn table.methods) fun capture =>
        (.action (fun h => materialize h [call.argument]) "missing argument array" :
          ProgramStep ObjectId).bind fun array =>
          .read fun args =>
            let (it,ready) := PrivateGenerator.start args capture.owner receiver [call.argument]
            .write ready <|
              .write (Generators.transition ready it .executing)
                (.done (.delegated ⟨array,it,capture.owner,receiver⟩))

theorem issue_exact : At (issue kind table call) h (AsyncClassAll.issue kind call ⟨table,h⟩) := by
  intro arg u
  rw [issue,fetch,Runs.read_iff,choose_iff]
  constructor
  · rintro ⟨receiver,found,run⟩
    unfold AsyncClassAll.issue
    apply following found
    cases kind with
    | method =>
      obtain ⟨fn,t,step,done⟩ := Runs.bind_iff.mp run
      obtain ⟨ok,rfl⟩ := direct_iff.mp step
      cases done
      exact following ok rfl
    | generator =>
      obtain ⟨fn,t,step,tail⟩ := Runs.bind_iff.mp run
      obtain ⟨selected,rfl⟩ := getter_iff.mp step
      obtain ⟨capture,lookup,more⟩ := choose_iff.mp tail
      obtain ⟨arr,args,mat,go⟩ := Runs.bind_iff.mp more
      rw [Runs.read_iff,Runs.write_iff,Runs.write_iff] at go
      cases go
      apply following (selected_back selected)
      apply following lookup
      exact following (Runs.action_iff.mp mat) rfl
  · intro ok
    obtain ⟨receiver,fn,found,proof⟩ := AsyncClassAll.issued ok
    refine ⟨_,found,?_⟩
    cases kind with
    | method =>
      obtain ⟨_,rfl,rfl⟩ := proof
      unfold AsyncClassAll.issue at ok
      obtain ⟨_,base,tail⟩ := AsyncElements.bindSome ok
      cases base.symm.trans found
      obtain ⟨_,step,_⟩ := AsyncElements.bindSome tail
      exact Runs.bind_iff.mpr ⟨_,_,direct_iff.mpr ⟨step,rfl⟩,.done⟩
    | generator =>
      obtain ⟨capture,arr,args,it,suspended,selected,got,mat,start,rfl,rfl⟩ := proof
      refine Runs.bind_iff.mpr ⟨fn,h,getter_iff.mpr ⟨selected,rfl⟩,choose_iff.mpr
        ⟨_,got,Runs.bind_iff.mpr ⟨arr,args,Runs.action_iff.mpr mat,?_⟩⟩⟩
      rw [Runs.read_iff,start]
      exact .write (.write .done)

end JsProof.Test262.AsyncClassAllComposition
