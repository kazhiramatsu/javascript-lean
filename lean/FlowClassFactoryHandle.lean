import FlowClassFactoryWorld

/-! An exposed realm handle is an ordinary property in the shared heap.
    Reading the expected error domain must recover the stored identity. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.FactoryFlow
open Values Objects Factory
open Flow (Runs)

variable {s t : World} {target obj : ObjectId} {domain : Domain} {e : Expected}

def assign (target obj : ObjectId) : FreshFlow.Task Unit :=
  FreshFlow.choose (nameKey "realm") fun key =>
    FreshFlow.setup (Flow.ObjectEffect.normal (Flow.ObjectEffect.lift fun h =>
      Objects.set Fresh.noCalls h target key (.object obj) (.object target) h.nodes.length)
      fun
        | true => .done ()
        | false => .blocked "could not install realm handle")

theorem assign_iff {w u : Fresh.World} :
    Runs FreshFlow.machine (assign target obj) w () u ↔
    ∃ key h, nameKey "realm" = some key ∧
      Objects.Set Fresh.noCalls w.heap target key (.object obj) (.object target)
        w.heap.nodes.length (.normal true,h) ∧ {w with heap := h} = u := by
  rw [assign,FreshFlow.choose_iff]
  constructor
  · rintro ⟨key,named,op⟩
    obtain ⟨h,run,rfl⟩ := FreshFlow.setup_iff.mp op
    obtain ⟨accepted,_,called,last⟩ := Flow.ObjectEffect.normal_iff.mp run
    cases accepted <;> cases last
    exact ⟨key,h,named,Objects.set_iff.mpr (Runs.action_iff.mp called),rfl⟩
  · rintro ⟨key,h,named,set,rfl⟩
    exact ⟨key,named,FreshFlow.setup_iff.mpr ⟨_,Flow.ObjectEffect.normal_iff.mpr
      ⟨true,_,Runs.action_iff.mpr (Objects.set_iff.mp set),.done⟩,rfl⟩⟩

def attach (id : ObjectId) (domain : Domain) : Task Unit :=
  .read fun w =>
    let (obj,h) := w.state.heap.allocate {}
    .write {w with state := {w.state with heap := h}}
      ((sub (assign id obj)).bind fun _ =>
        .read fun after =>
        .write {after with handles := (obj,domain)::after.handles} (.done ()))

theorem attach_iff :
    Runs machine (attach target domain) s () t ↔
      Attached s.state s.handles target domain t.state t.handles ∧ t.origins = s.origins := by
  rw [attach,Runs.read_iff,Runs.write_iff,sub_bind]
  constructor
  · rintro ⟨⟨⟩,_,run,last⟩
    obtain ⟨key,h,named,set,rfl⟩ := assign_iff.mp run
    rw [Runs.read_iff,Runs.write_iff] at last
    cases last
    exact ⟨⟨key,h,named,set,rfl,rfl⟩,rfl⟩
  · obtain ⟨_,_,_⟩ := t
    rintro ⟨⟨key,h,named,set,eq,handles⟩,origins⟩
    dsimp only at eq handles origins
    subst_vars
    exact ⟨(),_,assign_iff.mpr ⟨key,h,named,set,rfl⟩,.read (.write .done)⟩

def resolve : Expected → Task Domain
  | .realm domain => .done domain
  | .member name => fetch (fun w => w.state.object name) fun id =>
    (sub (FreshFlow.member id "realm")).bind fun
      | .object handle => fetch (fun w => lookup handle w.handles) .done
      | _ => .blocked "realm handle is not an object"

theorem resolve_iff :
    Runs machine (resolve e) s domain t ↔ e.resolve s = some domain ∧ s = t := by
  cases e with
  | realm d =>
    rw [resolve,Runs.done_iff,Expected.resolve]
    exact ⟨fun ⟨rfl,rfl⟩ => ⟨rfl,rfl⟩,fun ⟨eq,rfl⟩ => by cases eq; exact ⟨rfl,rfl⟩⟩
  | member name =>
    rw [resolve,fetch_iff]
    constructor
    · rintro ⟨id,found,rest⟩
      obtain ⟨v,_,run,tail⟩ := sub_bind.mp rest
      obtain ⟨read,rfl⟩ := FreshFlow.member_iff.mp run
      cases v with
      | object handle =>
        obtain ⟨_,actual,done⟩ := fetch_iff.mp tail
        cases done
        rw [Expected.resolve,found]
        dsimp only [Option.bind_eq_bind,Option.bind_some]
        rw [read]
        exact ⟨actual,rfl⟩
      | _ => cases tail
    · rintro ⟨ok,rfl⟩
      obtain ⟨id,handle,found,read,actual⟩ := resolved ok
      exact ⟨id,found,sub_bind.mpr ⟨_,_,FreshFlow.member_iff.mpr ⟨read,rfl⟩,
        fetch_iff.mpr ⟨_,actual,.done⟩⟩⟩

end JsProof.Test262.Classes.FactoryFlow
