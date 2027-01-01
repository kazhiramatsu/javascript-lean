import FlowClassScopeChildren

set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.ScopeFlow
open Values Objects PrivateScope
open Flow (Runs)
open ClassFlow (ProgramStep)
open Flow.Effect (Implements)

def allocate (proto : Option ObjectId) : WorldStep ObjectId :=
  scope (fun _ => ClassFlow.allocate proto)

def make (tmpl : Template) : WorldStep ObjectId :=
  (allocate (some tmpl.plan.proto)).bind fun receiver =>
  (side tmpl.plan.instanceSide tmpl.plan.ctor receiver).bind fun _ =>
  (children tmpl.plan.env receiver false tmpl.children).bind fun _ => .done receiver

variable {w t : World} {r : ObjectId}

theorem allocation {proto : Option ObjectId} :
    Runs machine (allocate proto) w r t ↔
      let p := w.state.heap.allocate {prototype := proto}
      p.1 = r ∧ w.withHeap p.2 = t := by
  rw [allocate,scope_iff]
  constructor
  · rintro ⟨h,step,rfl⟩
    rw [ClassFlow.allocate,Runs.action_iff,Option.some.injEq,ClassFlow.pair_iff] at step
    obtain ⟨rfl,rfl⟩ := step
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨_,Runs.action_iff.mpr rfl,rfl⟩

theorem make_iff {tmpl : Template} :
    Runs machine (make tmpl) w r t ↔ tmpl.make w = some (r,t) := by
  rw [make,Runs.bind_iff,Template.make]
  constructor
  · rintro ⟨receiver,u,alloc,rest⟩
    obtain ⟨rfl,rfl⟩ := allocation.mp alloc
    obtain ⟨s,installed,tail⟩ := side_bind.mp rest
    obtain ⟨_,z,kids,done⟩ := Runs.bind_iff.mp tail
    obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp done
    have group := children_iff.mp kids
    dsimp only [World.withHeap] at installed group
    dsimp only [Option.bind_eq_bind]
    rw [installed]
    dsimp only [Option.bind_some]
    rw [group]
    rfl
  · intro ok
    obtain ⟨s,installed,rest⟩ := splitBind ok
    obtain ⟨z,kids,last⟩ := splitBind rest
    cases last
    exact ⟨_,_,allocation.mpr ⟨rfl,rfl⟩,side_bind.mpr
      ⟨s,installed,Runs.bind_iff.mpr ⟨(),_,children_iff.mpr kids,.done⟩⟩⟩

def selectTemplate (p : Path) : WorldStep Template :=
  .read fun w => match p.eval w.state.heap with
    | none => .blocked "missing nested class"
    | some ctor =>
      match lookup ctor w.templates with
      | none => .blocked "missing constructor template"
      | some tmpl => .done tmpl

theorem template_iff {p : Path} {tmpl : Template} :
    Runs machine (selectTemplate p) w tmpl t ↔
      ∃ ctor, p.eval w.state.heap = some ctor ∧ lookup ctor w.templates = some tmpl ∧ w = t := by
  rw [selectTemplate,Runs.read_iff]
  cases p.eval w.state.heap with
  | none => exact ⟨fun bad => (by cases bad),fun ⟨_,bad,_⟩ => by cases bad⟩
  | some ctor =>
    dsimp only
    constructor
    · intro run
      refine ⟨ctor,rfl,?_⟩
      cases found : lookup ctor w.templates with
      | none => rw [found] at run; cases run
      | some x => rw [found] at run; rw [Option.some.injEq]; exact Runs.done_iff.mp run
    · rintro ⟨_,eq,found,rfl⟩
      cases eq
      rw [found]
      exact .done

def create (name : String) (source : Option Path) : WorldStep Unit :=
  .read fun s =>
  if (lookup name s.state.heap.extra.locals).isNone then
    let getNew := match source with
      | none => allocate none
      | some p => (selectTemplate p).bind make
    getNew.bind fun i =>
      .read fun u => .write {u with state := u.state.addLocal name i} (.done ())
  else .blocked "local already declared"

theorem create_iff {name : String} {source : Option Path} :
    Runs machine (create name source) w () t ↔ PrivateScope.create w name source = some t := by
  rw [create.eq_def,Runs.read_iff,PrivateScope.create.eq_def]
  cases present : (lookup name w.state.heap.extra.locals).isNone with
  | false => constructor <;> intro bad <;> cases bad
  | true =>
    dsimp only
    rw [ite_eq_left rfl]
    rw [Runs.bind_iff]
    cases source with
    | none =>
      constructor
      · rintro ⟨i,u,issued,last⟩
        obtain ⟨rfl,rfl⟩ := allocation.mp issued
        rw [Runs.read_iff,Runs.write_iff,Runs.done_iff] at last
        exact congrArg some last.2
      · intro ok
        cases ok
        exact ⟨_,_,allocation.mpr ⟨rfl,rfl⟩,.read (.write .done)⟩
    | some path =>
      constructor
      · rintro ⟨i,u,issued,last⟩
        obtain ⟨tmpl,z,first,rest⟩ := Runs.bind_iff.mp issued
        obtain ⟨ctor,lookupPath,ready,rfl⟩ := template_iff.mp first
        rw [Runs.read_iff,Runs.write_iff,Runs.done_iff] at last
        obtain ⟨_,rfl⟩ := last
        dsimp only [Option.bind_eq_bind,Option.bind_some,guard]
        rw [lookupPath]
        dsimp only [Option.bind_some]
        rw [ready]
        dsimp only [Option.bind_some]
        rw [make_iff.mp rest]
        rfl
      · intro ok
        obtain ⟨_,_,rest⟩ := splitBind ok
        obtain ⟨ctor,lookupPath,rest⟩ := splitBind rest
        obtain ⟨tmpl,found,rest⟩ := splitBind rest
        obtain ⟨⟨i,u⟩,made,last⟩ := splitBind rest
        cases last
        exact ⟨i,u,Runs.bind_iff.mpr ⟨tmpl,w,template_iff.mpr
          ⟨ctor,lookupPath,found,rfl⟩,make_iff.mpr made⟩,.read (.write .done)⟩

end JsProof.Test262.Classes.ScopeFlow
