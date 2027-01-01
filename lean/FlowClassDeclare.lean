import FlowClassLayout

set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.ClassFlow
open Values Objects
open Flow (Plan Runs)
open Flow.Effect (Implements)

def parentClass (cls : ClassDecl) (h : Store) : Option (Option Installed) :=
  match cls.parent with
  | none => some none
  | some p => (lookup p h.extra.classes).map some

def register (name : String) (parent : Option Installed) (l : Layout) (h : Store) : Store :=
  let installed : Installed := ⟨l.ctor,l.proto,inherited parent ++ [l.perInstance]⟩
  {h with extra := {h.extra with classes := (name,installed)::h.extra.classes}}

def declaration (n : Nat) (cls : ClassDecl) : Operation Unit :=
  fetch (parentClass cls) fun parent =>
  (connect parent).bind fun l =>
  (build l cls.members).bind fun layout =>
  .read fun h => .write (register cls.name parent layout h)
    (layer n layout.ctor layout.perClass)

private def prepareClass (n : Nat) (cls : ClassDecl) (parent : Option Installed)
    (h : Store) : Option Initialized := do
  let (l,u) ← links h parent
  let (layout,v) ← l.build u cls.members
  initLayer (applyCode n) layout.ctor (register cls.name parent layout v) layout.perClass

theorem declaration_iff (n : Nat) (cls : ClassDecl) :
    Implements machine (declaration n cls) (fun h => declare (applyCode n) h cls) := by
  have ok : Implements machine (declaration n cls)
      (fun h => (parentClass cls h).bind (fun p => prepareClass n cls p h)) := by
    unfold declaration
    refine fetched (g := prepareClass n cls) ?_
    intro p
    unfold prepareClass
    refine then_iff (connect_iff p) (g := fun l u => do
      let (a,v) ← l.build u cls.members
      initLayer (applyCode n) a.ctor (register cls.name p a v) a.perClass) ?_
    intro l
    refine then_iff (build_iff l cls.members) (g := fun a v =>
      initLayer (applyCode n) a.ctor (register cls.name p a v) a.perClass) ?_
    intro a h out t
    rw [Runs.read_iff,Runs.write_iff]
    exact layer_iff _ _ _
  intro h out t
  rw [ok]
  dsimp only [parentClass,declare]
  cases cls.parent <;> rfl

def setup (n : Nat) : List ClassDecl → Operation Unit
  | [] => .done (.normal ())
  | c::cs => Flow.ObjectEffect.next (declaration n c) (fun _ => setup n cs)

theorem setup_iff (n : Nat) (cs : List ClassDecl) :
    Implements machine (setup n cs) (fun h => declarations (applyCode n) h cs) := by
  induction cs with
  | nil => exact Implements.done _
  | cons c cs ih => exact Flow.ObjectEffect.chain (declaration_iff n c) (fun _ => ih)

theorem initialized {n : Nat} {cs : List ClassDecl} {h t : Store}
    {out : Objects.Completion Unit} :
    Flow.VM.Trace expand (Flow.VM.start (setup n cs) h) (Flow.VM.start (.done out) t) ↔
      declarations (applyCode n) h cs = some (out,t) :=
  Flow.Effect.Implements.trace (setup_iff n cs)

end JsProof.Test262.Classes.ClassFlow
