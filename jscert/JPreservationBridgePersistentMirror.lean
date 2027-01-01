import JPreservationBridgePersistentModern
import JPreservationBridgePersistentLabel

/-!
A lookup-based relation between the shadowing list of Test262 and the
JSCert property table. It relates all admitted global names, including
ones absent from this assertion; own undefined is not absence. The two
models may allocate different internal storage on repeated writes.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Persistent
open Concrete Total Window Control
open JsProof.Test262
open JsProof.Test262.Completions (Scalar Assertion Observation World Completion Event returned)
open JsProof.Test262.Completions.Flow (Statement evaluate Listed driver)
open JsProof.Test262.Runtime (Lexeme)
open Cases
open Switch (Exact)
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st mid post : St} {cx : Ctx} {strict : Bool} {a : Assertion}

open Total.Heap
open Local (Parsed)
open Comparison.Mutable (Counter request)
open Property (Table Frame Current root caller readOwn admits admitted)
variable {base : St} {src : E .t_string} {file : Prog} {out : Out} {p : Counter}
  {item : Objects.Value} {word : Values.Text}

variable {w t : World} {obs : Observation} {hit : Bool}

inductive Matches : Option Completions.Cell → Option Objects.Descriptor → Prop where
  | missing : Matches none none
  | written : Matches (some (.data (.bool false)))
      (some (.data (.primitive (.flag false)) true true true))

theorem Matches.presence {c : Option Completions.Cell} {d : Option Objects.Descriptor}
    (h : Matches c d) : c.isSome = d.isSome := by
  cases h <;> rfl

structure Mirror (base : St) (w : World) : Prop where
  table : Table base
  names : ∀ name, admits (GeneratorMeta.ascii name) = true →
    Matches (Completions.lookup name w.globals)
      (readOwn base.val root.val (.string (GeneratorMeta.ascii name)))

theorem Mirror.start : Mirror F.state_initial_0 {} := by
  refine ⟨.start,?_⟩
  intro name ok
  have init : readOwn F.state_initial_0.val root.val (.string (GeneratorMeta.ascii name)) = none :=
    (congrArg (fun s => readOwn s root.val (.string (GeneratorMeta.ascii name))) state_projection).trans
      (admitted.mp ok).2.1
  rw [init]
  exact .missing

theorem Mirror.available (h : Mirror base w) (ok : admits (field p) = true) :
    Available base p := by
  refine ⟨h.table,ok,?_⟩
  have match_ := h.names p.name ok
  change Matches _ (readOwn base.val root.val (.string (field p))) at match_
  generalize e : readOwn base.val root.val (.string (field p)) = r at match_
  generalize Completions.lookup p.name w.globals = cell at match_
  cases match_ with
  | missing => exact .inl rfl
  | written => exact .inr ⟨_,h.table,p.valid,e⟩

theorem Mirror.before (h : Mirror base w) (ok : admits (field p) = true)
    (initial : Binding cfg base p st hit item) :
    presentAt w p = hit := by
  have observed := (h.names p.name ok).presence
  change presentAt w p = (readOwn base.val root.val (.string (field p))).isSome at observed
  rw [observed,initial.previous]
  cases hit <;> rfl

theorem Mirror.after (h : Mirror base w) (newer : Modern w a obs t p)
    (legacy : Work cfg base p file st mid post) :
    Mirror post t := by
  refine ⟨legacy.written.table,?_⟩
  intro name ok
  rw [newer.globals]
  by_cases same : p.name = name
  · subst name
    rw [installed]
    change Matches _ (readOwn post.val root.val (.string (field p)))
    rw [legacy.written.found]
    exact .written
  · have different : Objects.Key.string (GeneratorMeta.ascii name) ≠ .string (field p) :=
      fun eq => same (label_injective (Objects.Key.string.inj eq.symm))
    rw [p.unrelated _ same, legacy.frame.others _ different]
    exact h.names name ok

theorem Mirror.log (h : Mirror base w) (ok : admits (field p) = true)
    (newer : Modern w a obs t p) (initial : Binding cfg base p st hit item) :
    obs.events = eventsAt p hit := by
  rw [newer.events,h.before ok initial]

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Persistent
