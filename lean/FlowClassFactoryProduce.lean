import FlowClassFactoryHandle
import Test262ClassFactoryRealm

/-! A factory constructs either the class itself or its instance.
    The binding and origin are committed after any host-handle write. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.FactoryFlow
open Values Objects Factory
open Flow (Runs)

variable {s t : World} {id : ObjectId} {f : Builder} {u : Use} {owner : ObjectId}

def result (info : Fresh.ClassInfo) (instantiate : Bool) : FreshFlow.Task ObjectId :=
  if instantiate then FreshFlow.create info else .done info.cls.ctor

theorem result_iff {info : Fresh.ClassInfo} {instantiate : Bool} {w v : Fresh.World} :
    Runs FreshFlow.machine (result info instantiate) w id v ↔ ResultOf w info instantiate id v := by
  cases instantiate with
  | true => exact FreshFlow.create_spec
  | false =>
    change Runs _ (.done info.cls.ctor) _ _ _ ↔ id = info.cls.ctor ∧ v = w
    exact ⟨fun ran => by cases ran; exact ⟨rfl,rfl⟩,fun ⟨rfl,rfl⟩ => .done⟩

def expose (id : ObjectId) (domain : Domain) (origin : Origin) : Task Unit :=
  if origin = .foreignFunction then attach id domain else .done ()

theorem expose_iff {domain : Domain} {origin : Origin} :
    Runs machine (expose id domain origin) s () t ↔
      Exposed s.state s.handles id domain origin t.state t.handles ∧ t.origins = s.origins := by
  rw [expose,Exposed]
  split
  · exact attach_iff
  · constructor
    · intro ran; cases ran; exact ⟨⟨rfl,rfl⟩,rfl⟩
    · obtain ⟨_,_,_⟩ := t
      rintro ⟨⟨state,handles⟩,origins⟩
      dsimp only at state handles origins
      subst_vars
      exact .done

def produce (f : Builder) (u : Use) : Task ObjectId :=
  (sub (FreshFlow.build none [] none ⟨f.items,none⟩)).bind fun info =>
  (sub (result info f.instanceResult)).bind fun id =>
  (expose id u.domain f.origin).bind fun _ =>
  .read fun w =>
  if info.cls.ctor < w.state.heap.nodes.length then
    .write {w with
      state := w.state.bind u.name (.object id)
      origins := (info.cls.ctor,u.domain)::w.origins} (.done info.cls.ctor)
  else .blocked "class allocation is not live"

theorem produce_iff :
    Runs machine (produce f u) s owner t ↔ Produced s f u owner t := by
  rw [produce,sub_bind]
  constructor
  · rintro ⟨info,w,made,more⟩
    obtain ⟨obj,built,inst,more⟩ := sub_bind.mp more
    obtain ⟨⟨⟩,next,shown,last⟩ := Runs.bind_iff.mp more
    obtain ⟨handle,origins⟩ := expose_iff.mp shown
    rw [Runs.read_iff] at last
    split at last
    · rename_i live
      rw [Runs.write_iff] at last
      cases last
      have fresh : Fresh.build s.state none [] none ⟨f.items,none⟩ = some (info,w) :=
        (FreshFlow.build_iff _ _ _ _).mp made
      have props := Fresh.lexical fresh
      exact ⟨props.1,live,congrArg (List.cons (info.cls.ctor,u.domain)) origins,
        info,w,obj,built,next.state,fresh,rfl,props.2.2.1,result_iff.mp inst,handle,rfl⟩
    · cases last
  · obtain ⟨_,_,handles⟩ := t
    rintro ⟨_,live,origins,info,w,obj,built,next,made,rfl,_,inst,shown,eq⟩
    dsimp only at eq origins
    subst_vars
    refine ⟨info,w,(FreshFlow.build_iff _ _ _ _).mpr made,sub_bind.mpr
      ⟨obj,built,result_iff.mpr inst,Runs.bind_iff.mpr
        ⟨(),⟨next,s.origins,handles⟩,expose_iff.mpr ⟨shown,rfl⟩,.read ?_⟩⟩⟩
    split
    · exact .write .done
    · rename_i bad; exact False.elim (bad live)

end JsProof.Test262.Classes.FactoryFlow
