import JModelLiteralSetter
import JModelLiteralObservation

/-!
A discarded arrow does not execute a body. Other clauses allocate
their home in the static initializer. C is visible only after the
initializer finishes, before the parameter and body reads are reported.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.LiteralPlan
open Test262 LiteralMethod Flow.Linear AsyncMachine
open GeneratorMeta (num)

def initBody : StaticBody → Task Unit
  | .arrow => emit fun h => ((),(h.allocate StaticArrow.arrowObject).2)
  | .literal n => fresh.bind fun home => dataProperty home "await" (num n)
  | .binding k => fresh.bind fun home => discard (install home k k.key true 1 .empty)
  | .reference k .. => fresh.bind fun home => reference home k

theorem initialize_eq (b : StaticBody) (h : Store) :
    effect (initBody b) h = (initializer h b).map (Prod.mk ()) := by
  cases b with
  | arrow => rfl
  | literal => exact data_eq _ _ _ _
  | reference => exact reference_eq _ _ _
  | binding k =>
    let n := h.allocate LiteralMethod.fresh
    change effect (discard (install n.1 k k.key true 1 .empty)) n.2 =
      (do pure (← once n.2 n.1 k k.key true 1 .empty).2 : Option Store).map (Prod.mk ())
    rw [discard,sequence,install_eq]
    cases once n.2 n.1 k k.key true 1 .empty with
    | none => rfl
    | some pair => cases pair; rfl

def reportClass (b : StaticBody) : Task Report :=
  .read fun h =>
    if h.extra.events = events b then
      match b with
      | .reference _ _ x y =>
        fetch (read h "fromParam") fun param =>
        fetch (read h "fromBody") fun body =>
        record [.same param (num x),.same body (num y)]
      | _ => finishWith none
    else .blocked "incorrect phase order"

theorem reported (b : StaticBody) (h : Store) :
    effect (reportClass b) h = (classResult b h).map packed := by
  unfold classResult
  rw [reportClass,effect,guard]
  split
  · cases b with
    | reference =>
      dsimp only [pure,Option.bind_eq_bind,Option.bind]
      rw [Flow.Linear.lookup]
      cases read h "fromParam" with
      | none => rfl
      | some =>
        dsimp only [Option.bind_eq_bind,Option.bind]
        rw [Flow.Linear.lookup]
        cases read h "fromBody" <;> rfl
    | _ => rfl
  · rfl

def priorBindings : StaticBody → Task Unit
  | .reference _ n _ _ =>
    (saveAs "await" (num n)).bind fun _ =>
    (saveAs "fromParam" .undef).bind fun _ => saveAs "fromBody" .undef
  | _ => .done ()

theorem prior_eq (b : StaticBody) :
    effect (priorBindings b) initial = some ((),prior b) := by
  cases b <;> rfl

def staticBlock (b : StaticBody) : Task Report :=
  (priorBindings b).bind fun _ =>
  (emit fun h => let s := StaticArrow.prepare h
                 (s.classInfo.ctor,s.heap)).bind fun id =>
  (initBody b).bind fun _ =>
  (saveAs "C" (.object id)).bind fun _ => reportClass b

theorem static_eq (b : StaticBody) :
    effect (staticBlock b) initial = (block b).map packed := by
  rw [staticBlock,sequence,prior_eq,Option.bind_eq_bind,Option.bind_some,sequence,
    emit_effect,Option.bind_eq_bind,Option.bind_some,sequence,initialize_eq,block]
  dsimp only
  cases initializer (StaticArrow.prepare (prior b)).heap b with
  | none => rfl
  | some => exact reported _ _

end JsProof.JSCert.Registered.LiteralPlan
