import FlowAnnexConflictScope
import FlowAnnexConflictObserve

/-!
The counted loop enters once and discharges the first unlabeled
break without visiting the update. The catch path must take the throw
branch and destructure the thrown object before entering the block.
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


open AnnexEval (blockValue)
open GeneratorMeta (num)
open AnnexIteration (each each_eq enumerate enumerate_eq)

def expected : TryFlow.Result V → Code State Unit
  | .normal (some (.primitive .undef)) => .done ()
  | _ => .blocked "unexpected completion"

def counted (form : Form) : Code State Unit :=
  .read fun s => fetch ((loop form).condition true s) fun enter =>
    insist enter <| (lexical .counted form .undef).bind fun _ =>
      let out : TryFlow.Result V := .stop none (blockValue form)
      match TryLoop.carry .undef out with
      | none => expected (TryLoop.discharge .undef out)
      | some _ => .blocked "break required before the update"

theorem counted_eq (form : Form) (s : State) :
    store (counted form) s = some (after s) := by
  change store ((lexical .counted form .undef).bind fun _ =>
    expected (TryLoop.discharge .undef (.stop none (blockValue form)))) s = _
  rw [store_then,lexical_eq]
  cases form <;> rfl

def handle (form : Form) : TryFlow.Result V → Code State Unit
  | .thrown (.object i) => .read fun s =>
    (isolate (exposed s) (property i "f")).bind fun
      | (.primitive .undef,_) => (lexical .caught form .undef).bind fun _ =>
        expected ((TryFlow.Result.normal (blockValue form)).fill .undef)
      | _ => .blocked "expected an absent catch property"
  | _ => .blocked "expected an object throw"

def catching (form : Form) : Code State Unit :=
  (Flow.Plan.done (.thrown (.object 2) : TryFlow.Result V)).bind (handle form)

theorem catching_eq (form : Form) (s : State) :
    store (catching form) s = some (after s) := by
  change store (handle form (.thrown (.object 2))) s = _
  rw [handle,store_read,store_bind,isolate_eq,property_eq,destructured]
  dsimp only [Option.map,Bind.bind,Option.bind,Site.binding,Objects.Value.undef]
  rw [store_then,lexical_eq]
  cases form <;> rfl

def surround (form : Form) : Site → Code State Unit
  | .enumeration => enumerate object 8 (lexical .enumeration form)
  | .iteration => each list (lexical .iteration form)
  | .counted => counted form
  | .caught => catching form
  | site => lexical site form site.binding

theorem surround_eq (form : Form) (site : Site) (s : State) :
    store (surround form site) s = some (after s) := by
  cases site with
  | block | selection => exact lexical_eq ..
  | counted => exact counted_eq ..
  | caught => exact catching_eq ..
  | enumeration =>
    have one : Objects.ForIn.run Objects.ForIn.still 8 object (Objects.ForIn.start 0) =
        some ([ascii "key"],object) := rfl
    rw [surround,enumerate_eq one,lexical_eq]
  | iteration =>
    obtain ⟨head,tail⟩ := AnnexCatch.pulled (num 0)
    change store (each (AnnexCatch.array (num 0)) _) s = _
    rw [each_eq head tail,lexical_eq]

theorem scope_iff :
    Trace (surround form site) s () t ↔ ScopeExecution form s site t := by
  rw [Trace,store_trace,surround_eq,Option.some.injEq]
  exact ⟨fun e => e ▸ reached site form s,fun e => e.final.symm⟩

theorem unchanged (ran : Trace (surround form site) s () t) :
    t.globals = s.globals ∧ t.locals = s.locals := by
  rw [(scope_iff.mp ran).final]
  exact ⟨rfl,rfl⟩

end JsProof.Test262.AnnexConflictComposition
