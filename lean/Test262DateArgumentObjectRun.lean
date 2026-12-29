import Test262DateCoercionRun
import ObjectArguments

/-! ToPrimitive never reads the properties of an object supplied as
the result of @@toPrimitive. Record each fresh allocation and prove
the same TypeError path for every representation of that result. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
namespace JsProof.Test262.DateArgumentObject
open Objects Objects.Dates DateArgument

inductive Form where
  | ordinary
  | array
  | arguments
  deriving Lean.ToExpr

def project : Form → Object
  | .ordinary => plain
  | .array => Arrays.build (some 8) 0 []
  | .arguments => Arguments.visible 7 []

structure Row where
  form : Form
  wantType : Bool
  deriving Lean.ToExpr

abbrev Program := List Row
def check (p : Program) := p.all Row.wantType

structure Allocated (w : Store) (o : Object) (i : ObjectId) (u : Store) : Prop where
  fresh : w.heap.node i = none
  placed : u.heap.node i = some o
  internal : u.internal i = none
  extension : w.extendsHeap u

inductive Runs (model : Form → Object) : Store → Program → Store → Prop where
  | done : Runs model w [] w
  | step : Allocated w (model r.form) i u →
      Execute (DateArgument.bind u (.object i)) (.typeError,(invoked u (.object i)).heap) →
      Observed (invoked u (.object i)) (.error r.wantType) .typeError t →
      Runs model t rows v → Runs model w (r::rows) v

theorem run (model : Form → Object) {w p} (pre : Ready w) (ok : check p = true) :
    ∃ v, Runs model w p v := by
  induction p generalizing w with
  | nil => exact ⟨_,.done⟩
  | cons r rows ih =>
    rw [check,List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨head,tail⟩ := ok
    obtain ⟨fresh,placed,internal,ext⟩ := World.pushed w (model r.form) none
    have bound := pre.keep ext
    have ran := bound.badObject w.heap.nodes.length
    obtain ⟨_,caught,more⟩ := observed (a := .error r.wantType)
      (bound.after (.object w.heap.nodes.length)) ran head
    obtain ⟨_,next⟩ := ih more tail
    exact ⟨_,.step ⟨fresh,placed,internal,ext⟩ ran caught next⟩

theorem history {model w p t} (steps : Runs model w p t) :
    t.heap.extra.events = w.heap.extra.events ++ List.replicate p.length DateCoercion.event := by
  induction steps with
  | done => rw [List.length_nil,List.replicate_zero,List.append_nil]
  | step allocated _ obs _ ih =>
    rw [ih,obs.keeps.1,events,allocated.extension.1,List.append_assoc,
      List.length_cons,List.replicate_succ]
    rfl

def Completed (model : Form → Object) (p : Program) : Prop :=
  ∃ t, Runs model initial p t ∧ t.heap.extra.events = List.replicate p.length DateCoercion.event

def Verified (p : Program) := Installed ∧ ∀ model, Completed model p

theorem verified {p} (ok : check p = true) : Verified p := by
  refine ⟨installed,?_⟩
  intro model
  obtain ⟨t,steps⟩ := run model ready ok
  exact ⟨t,steps,history steps⟩

theorem concrete {p} (proof : Verified p) : Completed project p := proof.2 _

end JsProof.Test262.DateArgumentObject
