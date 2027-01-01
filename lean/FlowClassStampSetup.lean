import FlowClassStampFields
import FlowClassDeclare

/-! Class bindings are installed before the static initializers. A
    failure during a declaration prevents subsequent declarations. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.Classes.StampFlow
open Values Objects Stamp
open Flow (Runs)
open Flow.Effect (Implements)
open ClassFlow (ProgramStep Operation)
open ClassFlow (fetch parentClass register connect build machine fetched
  then_iff connect_iff build_iff)

def declaration (cls : ClassDecl) : Operation Unit :=
  fetch (parentClass cls) fun parent =>
  (connect parent).bind fun l =>
  (build l cls.members).bind fun layout =>
  .read fun h => .write (register cls.name parent layout h)
    (layer layout.ctor layout.perClass)

private def prepareClass (cls : ClassDecl) (parent : Option Installed)
    (h : Store) : Option Initialized := do
  let (l,u) ← links h parent
  let (layout,v) ← l.build u cls.members
  installLayer layout.ctor (register cls.name parent layout v) layout.perClass

theorem declaration_iff (cls : ClassDecl) :
    Implements machine (declaration cls) (fun h => Stamp.introduce h cls) := by
  have ok : Implements machine (declaration cls)
      (fun h => (parentClass cls h).bind (fun p => prepareClass cls p h)) := by
    unfold declaration
    refine fetched (g := prepareClass cls) ?_
    intro p
    unfold prepareClass
    refine then_iff (connect_iff p) (g := fun l u => do
      let (a,v) ← l.build u cls.members
      installLayer a.ctor (register cls.name p a v) a.perClass) ?_
    intro l
    refine then_iff (build_iff l cls.members) (g := fun a v =>
      installLayer a.ctor (register cls.name p a v) a.perClass) ?_
    intro a h out t
    rw [Runs.read_iff,Runs.write_iff]
    exact layer_iff _ _
  intro h out t
  rw [ok]
  dsimp only [parentClass,Stamp.introduce]
  cases cls.parent <;> rfl


def setup : List Stamp.Decl → ProgramStep Unit
  | [] => .done ()
  | d :: rest => Flow.ObjectEffect.normal (declaration d.spec) fun _ => setup rest

theorem setup_iff {ds : List Stamp.Decl} {h u : Store} :
    Runs machine (setup ds) h () u ↔ Declared h ds u := by
  induction ds generalizing h with
  | nil =>
    constructor
    · intro run; cases run; exact .done
    · intro ok; cases ok; exact .done
  | cons d ds ih =>
    rw [setup,Flow.ObjectEffect.normal_iff]
    constructor
    · rintro ⟨⟨⟩,_,first,more⟩
      exact .next ((declaration_iff _).mp first) (ih.mp more)
    · intro chain
      cases chain with
      | next first more => exact ⟨(),_,(declaration_iff _).mpr first,ih.mpr more⟩

end JsProof.Test262.Classes.StampFlow
