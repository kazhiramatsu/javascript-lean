import FlowClassScopeWorld

set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.ScopeFlow
open Values Objects PrivateScope
open Flow (Runs)
open ClassFlow (ProgramStep)
open Flow.Effect (Implements)

def extend (outer : List Scope) (r : ObjectId) (child : Child) : WorldStep Unit :=
  (startLayout outer child.entries).bind fun p =>
  (side p.staticSide p.ctor p.ctor).bind fun _ =>
  (scope (fun _ => Flow.ObjectEffect.prepare
    (fun h => define h r child.name (.fresh (.object p.ctor))))).bind fun _ =>
  .read fun world => .write {world with templates := (p.ctor,⟨p,[]⟩)::world.templates} (.done ())

variable {w t : World} {r : ObjectId} {staticSide : Bool} {outer : List Scope}

theorem extend_iff {child : Child} :
    Runs machine (extend outer r child) w () t ↔ child.build outer r w = some t := by
  rw [extend,begin_bind,Child.build]
  constructor
  · rintro ⟨p,s,build,more⟩
    obtain ⟨u,started,tail⟩ := side_bind.mp more
    obtain ⟨_,_,issued,done⟩ := Runs.bind_iff.mp tail
    obtain ⟨h,put,rfl⟩ := scope_iff.mp issued
    rw [Runs.read_iff,Runs.write_iff,Runs.done_iff] at done
    obtain ⟨_,rfl⟩ := done
    have changed := Flow.ObjectEffect.prepare_iff.mp put
    change define u.heap r child.name _ = _ at changed
    change p.staticSide.run p.ctor p.ctor s = _ at started
    dsimp only [Option.bind_eq_bind]
    rw [build]
    dsimp only [Option.bind_some]
    rw [started]
    dsimp only [Option.bind_some]
    rw [changed]
    rfl
  · intro ok
    obtain ⟨⟨p,s⟩,built,rest⟩ := splitBind ok
    obtain ⟨u,started,rest⟩ := splitBind rest
    obtain ⟨h,defined,last⟩ := splitBind rest
    cases last
    refine ⟨p,s,built,side_bind.mpr ⟨u,started,Runs.bind_iff.mpr
      ⟨(),_,scope_iff.mpr ⟨h,?_,rfl⟩,.read (.write .done)⟩⟩⟩
    exact Flow.ObjectEffect.prepare_iff.mpr defined

def children (outer : List Scope) (r : ObjectId) (flag : Bool) :
    List Child → WorldStep Unit
  | [] => .done ()
  | c::cs =>
    if c.isStatic == flag then (extend outer r c).bind fun _ => children outer r flag cs
    else children outer r flag cs

theorem children_iff {cs : List Child} :
    Runs machine (children outer r staticSide cs) w () t ↔
      installChildren outer r staticSide w cs = some t := by
  induction cs generalizing w with
  | nil => rw [children,installChildren,Runs.done_iff,and_iff_right rfl,Option.some.injEq]
  | cons c cs ih =>
    rw [children,installChildren]
    split
    · rw [Runs.bind_iff]
      constructor
      · rintro ⟨_,_,head,tail⟩
        rw [extend_iff.mp head]
        exact ih.mp tail
      · intro ok
        obtain ⟨_,head,tail⟩ := splitBind ok
        exact ⟨_,_,extend_iff.mpr head,ih.mpr tail⟩
    · exact ih

theorem installed_iff {cs : List Child} :
    Runs machine (children outer r staticSide cs) w () t ↔
      InstalledChildren outer r staticSide w cs t := by
  rw [children_iff]
  refine ⟨children_installed,?_⟩
  intro ok
  induction ok with
  | done => rfl
  | skip nope _ ih =>
    rw [installChildren,ite_eq_right (fun e => nope (beq_iff_eq.mp e))]
    exact ih
  | next yes built _ _ initialized published _ ih =>
    rw [installChildren,ite_eq_left (beq_iff_eq.mpr yes),Child.build]
    dsimp only [Option.bind_eq_bind]
    rw [built]
    dsimp only [Option.bind_some]
    rw [initialized]
    dsimp only [Option.bind_some]
    rw [published]
    exact ih

def initialWorld : World := ⟨PrivateScope.initial,[]⟩

def start (cl : Class) : WorldStep Unit :=
  (startLayout [] cl.entries).bind fun p =>
  (side p.staticSide p.ctor p.ctor).bind fun _ =>
  .read fun u => .write ⟨u.state.addLocal cl.name p.ctor,[(p.ctor,⟨p,cl.children⟩)]⟩
    (children p.env p.ctor true cl.children)

theorem start_iff {cl : Class} :
    Runs machine (start cl) initialWorld () t ↔ Ready cl t := by
  rw [start,begin_bind]
  constructor
  · rintro ⟨p,s,built,rest⟩
    obtain ⟨u,installed,finish⟩ := side_bind.mp rest
    rw [Runs.read_iff,Runs.write_iff] at finish
    obtain ⟨ctor,_,env⟩ := fresh_scope built
    exact .start built ctor env installed (installed_iff.mp finish)
  · intro ok
    cases ok with
    | start built _ _ installed kids =>
      exact ⟨_,_,built,side_bind.mpr ⟨_,installed,.read (.write (installed_iff.mpr kids))⟩⟩

end JsProof.Test262.Classes.ScopeFlow
