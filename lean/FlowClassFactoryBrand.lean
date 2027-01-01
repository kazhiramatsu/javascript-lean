import FlowClassFactoryHandle
import Test262ClassFactoryCall

/-! The private-name check is an observation of the selected call. The
    Flow machine still enters the method and returns an actual TypeError.
    The callee owner selects the realm, never the receiver or caller. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.FactoryFlow
open Values Objects Factory
open Flow (Runs)

variable {s t : World} {expected actual : Domain} {d : Fresh.Dispatch} {post : Fresh.Post}

def inspect (d : Fresh.Dispatch) : FreshFlow.Task Fresh.Request :=
  FreshFlow.choose (accessOf d) fun a =>
    FreshFlow.prepare a d.closure.ctx d.receiver d.args

theorem inspect_iff {w u : Fresh.World} {r : Fresh.Request} :
    Runs FreshFlow.machine (inspect d) w r u ↔ ∃ a, d.closure.item.body = .access a ∧
      Fresh.Prepared a d.closure.ctx d.receiver d.args r ∧ w = u := by
  rw [inspect,FreshFlow.choose_iff]
  constructor
  · rintro ⟨a,tag,ran⟩
    exact ⟨a,access_of tag,FreshFlow.prepare_iff.mp ran⟩
  · rintro ⟨a,tag,prep⟩
    exact ⟨a,by rw [accessOf,tag],FreshFlow.prepare_iff.mpr prep⟩

def checkBrand (d : Fresh.Dispatch) (post : Fresh.Post) (expected : Domain) : Task Domain :=
  (sub (inspect d)).bind fun request =>
  .read fun w =>
  if request.address.owner = d.closure.ctx.owner ∧
      findSlot w.state.heap request.address = none then
    (sub (FreshFlow.invokeFrom d post)).bind fun
    | .typeError => fetch (fun w => lookup d.closure.ctx.owner w.origins) fun actual =>
      if actual = expected then .done actual else .blocked "different TypeError realm"
    | _ => .blocked "private access did not throw TypeError"
  else .blocked "missing brand required"

def WrongBrand (s : World) (d : Fresh.Dispatch) (actual : Domain) : Prop :=
  ∃ a r, d.closure.item.body = .access a ∧ Fresh.Prepared a d.closure.ctx d.receiver d.args r ∧
    r.address.owner = d.closure.ctx.owner ∧ findSlot d.state.heap r.address = none ∧
    lookup d.closure.ctx.owner s.origins = some actual

theorem checkBrand_iff :
    Runs machine (checkBrand d post expected) {s with state := d.state} actual t ↔
      WrongBrand s d actual ∧ actual = expected ∧ t = {s with state := d.state} := by
  rw [checkBrand,sub_bind]
  constructor
  · rintro ⟨r,_,test,rest⟩
    obtain ⟨a,tag,prep,rfl⟩ := inspect_iff.mp test
    rw [Runs.read_iff] at rest
    split at rest
    · rename_i checks
      obtain ⟨out,_,called,last⟩ := sub_bind.mp rest
      have fail := FreshFlow.missing_brand tag prep checks.2 post
      obtain ⟨rfl,rfl⟩ := fail.deterministic called
      obtain ⟨domain,found,decided⟩ := fetch_iff.mp last
      split at decided <;> cases decided
      exact ⟨⟨a,r,tag,prep,checks.1,checks.2,found⟩,by assumption,rfl⟩
    · cases rest
  · rintro ⟨⟨a,r,tag,prep,own,missing,found⟩,rfl,rfl⟩
    refine ⟨r,_,inspect_iff.mpr ⟨a,tag,prep,rfl⟩,.read ?_⟩
    split
    · refine sub_bind.mpr ⟨_,_,FreshFlow.missing_brand tag prep missing post,
        fetch_iff.mpr ⟨actual,found,?_⟩⟩
      rw [ite_eq_left rfl]
      exact .done
    · rename_i bad; exact False.elim (bad ⟨own,missing⟩)

end JsProof.Test262.Classes.FactoryFlow
