import FlowAsyncElementsPrivate

/-! The getter is invoked on the actual receiver. A lookup must find
    its lexical private method with the same capture before argument
    array construction begins. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncElementsComposition
open Values Objects Classes Classes.ClassFlow
open Flow (Runs)

open Classes.PrivateGenerator (Table Selected)
variable {h t u : Store}

variable {table : Table} {receiver id : ObjectId} {name : String}

def getMethod (table : Table) (receiver : ObjectId) (name : String) : ProgramStep ObjectId :=
  choose (nameKey name) fun key =>
    fetch (fun h => h.node receiver) fun o =>
    choose (o.own key) fun
      | .accessor (some getter) none false true =>
        choose (Classes.lookup getter table.getters) fun capture =>
        fetch (fun h => findSlot h ⟨receiver,capture.owner,capture.label⟩) fun
          | .method id => require (Classes.lookup id table.methods = some capture) (.done id)
          | _ => .blocked "missing private generator"
      | _ => .blocked "unexpected generator accessor"

theorem selected_back {w : PrivateGenerator.World} (ok : Selected w receiver name id) :
    PrivateGenerator.select w receiver name = some id := by
  obtain ⟨key,getter,capture,o,label,node,own,lookup,registered,slot,_⟩ := ok
  unfold PrivateGenerator.select
  apply following label
  apply following node
  apply following own
  apply following lookup
  apply following slot
  exact following (show guard _ = (some () : Option Unit) from
    by rw [guard,ite_eq_left registered]; rfl) rfl

theorem getter_iff :
    Runs machine (getMethod table receiver name) h id t ↔
      Selected ⟨table,h⟩ receiver name id ∧ t = h := by
  rw [getMethod,choose_iff]
  constructor
  · rintro ⟨key,label,run⟩
    rw [fetch,Runs.read_iff,choose_iff] at run
    obtain ⟨o,node,run⟩ := run
    obtain ⟨d,own,rest⟩ := choose_iff.mp run
    cases d with
    | data => cases rest
    | accessor getter setter e c =>
      cases getter <;> cases setter <;> cases e <;> cases c <;> try cases rest
      obtain ⟨capture,lookup,run⟩ := choose_iff.mp rest
      rw [fetch,Runs.read_iff,choose_iff] at run
      obtain ⟨slot,hit,last⟩ := run
      cases slot with
      | method fn =>
        dsimp only at last
        rw [require] at last
        split at last
        next registered =>
          cases last
          refine ⟨PrivateGenerator.selected ?_,rfl⟩
          unfold PrivateGenerator.select
          apply following label
          apply following node
          apply following own
          apply following lookup
          apply following hit
          exact following (show guard _ = (some () : Option Unit) from
            by rw [guard,ite_eq_left registered]; rfl) rfl
        · cases last
      | _ => cases last
  · rintro ⟨⟨key,getter,capture,o,label,node,own,lookup,registered,slot,_⟩,rfl⟩
    refine ⟨key,label,.read (choose_iff.mpr ⟨o,node,choose_iff.mpr
      ⟨_,own,choose_iff.mpr ⟨_,lookup,.read (choose_iff.mpr ⟨_,slot,?_⟩)⟩⟩⟩)⟩
    dsimp only
    rw [require,ite_eq_left registered]
    exact .done

end JsProof.Test262.AsyncElementsComposition
