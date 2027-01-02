import FlowAnnexConflictResolve

/-!
A lexical fence suppresses just the Annex B variable binding.
The block still allocates a callable function with a shadowing lexical
binding. On scope exit the two pops must expose the original outer
value and then remove it. Neither pop rolls back the allocation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.AnnexConflictComposition
open Objects Objects.Compound Flow.Linear AnnexConflict
open Values (Text)
open AnnexEval (State V Home Form)
open GeneratorMeta (ascii key)
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
variable {site : Site} {form : Form}
   {s t : State} {home : Home} {text : Text} {strict : Bool}


open AnnexEvalComposition (enter enter_eq choose choose_eq)

def fields : Projection State Inner :=
  projection Inner.state (fun m state => {m with state})
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

def push (b : AnnexEval.Literal) : Code Inner Unit :=
  (fields.lift id (enter b)).bind fun v =>
    .read fun m => .write {m with env := v :: m.env} (.done ())

theorem push_eq (m : Inner) (b : AnnexEval.Literal) :
    effect (push b) m = some ((),shadow b m) := by
  rw [push,sequence,lift_eq,enter_eq]
  rfl

def frame (outer : V) : Code Inner Unit :=
  (push .undef).bind fun _ =>
    (modify leave).bind fun _ =>
      .read fun m => insist (decide (m.env.head? = some outer)) (modify leave)

theorem frame_eq (outer : V) (s : State) (tail : List V) :
    effect (frame outer) ⟨outer::tail,s⟩ = some ((),⟨tail,after s⟩) := by
  rw [frame,sequence,push_eq]
  change effect ((modify leave).bind fun _ =>
    .read fun m => insist (decide (m.env.head? = some outer)) (modify leave))
      (shadow .undef ⟨outer::tail,s⟩) = _
  rw [sequence]
  change effect (insist (decide (some outer = some outer)) (modify leave))
    (leave (shadow .undef ⟨outer::tail,s⟩)) = _
  rw [decide_eq_true rfl]
  rfl

def lexical (site : Site) (form : Form) (v : V) : Code State Unit :=
  insist (!permitted .f [⟨site.boundary,.f⟩]) <|
    (choose form.control).bind fun
      | .alternate => .blocked "the alternate declaration cannot run"
      | .f => .read fun s =>
        (isolate (Inner.mk [v] s) (frame v)).bind fun out => .write out.2.state (.done ())

theorem lexical_eq (site : Site) (form : Form) (v : V) (s : State) :
    store (lexical site form v) s = some (after s) := by
  have selected : effect (choose form.control) s = some (.f,s) := by
    rw [choose_eq,← AnnexEval.Form.selected,AnnexEval.selects];rfl
  rw [lexical,pattern_blocks _ (constrained site)]
  dsimp only [Bool.not,insist]
  rw [ite_eq_left rfl,store_continue selected]
  dsimp only
  rw [store_read,store_bind,isolate_eq,frame_eq v s []]
  rfl

theorem lexical_iff :
    Trace (lexical site form site.binding) s () t ↔ lexicalBody site form s = some t := by
  rw [Trace,store_trace,lexical_eq,lexical_step]

end JsProof.Test262.AnnexConflictComposition
