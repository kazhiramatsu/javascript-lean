import JPreservationBridgeTriedObserve
import JPreservationBridgeTriedGlobal
import JPreservationBridgeTriedStrict
import JPreservationBridgePersistentLabel

/-!
Link the observable final counters to the actual global heap across
multiple calls. A repeated name forces the same reuse decision in both
models. Strict calls use successive fresh environment addresses. The
comparison covers direct eval calls. The modern driver also publishes
the outer assertion variable completion, which cannot be a counter.
-/
namespace JsProof.JSCert.Typed.Invariant.Script.Comparison.Tried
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
open Local (Parsed FreshEval strictRoot inEval)
open Comparison.Mutable (request)
open Property (Table Frame Current root caller readOwn admits admitted)
variable {base start : St} {src : E .t_string} {file : Prog} {out : Out} {p : Program}
  {item : Objects.Value} {n : Nat} {hit : Bool}

variable {w t : World} {obs : Observation}

inductive Matches : Option Completions.Cell → Option Objects.Descriptor → Prop where
  | missing : Matches none none
  | written (n : Nat) : Matches (some (.data (.num n)))
      (some (.data (.primitive (.number (.ofNat n))) true true true))

theorem Matches.presence {c : Option Completions.Cell} {d : Option Objects.Descriptor}
    (h : Matches c d) : c.isSome = d.isSome := by
  cases h <;> rfl

structure Mirror (base : St) (w : World) : Prop where
  table : Table base
  names : ∀ name, Completions.Flow.variableName name = true → admits (GeneratorMeta.ascii name) = true →
    Matches (Completions.lookup name w.globals)
      (readOwn base.val root.val (.string (GeneratorMeta.ascii name)))

theorem Mirror.initialGlobal : Mirror F.state_initial_0 {} := by
  refine ⟨.start,?_⟩
  intro name variableName ok
  have init : readOwn F.state_initial_0.val root.val (.string (GeneratorMeta.ascii name)) = none :=
    (congrArg (fun s => readOwn s root.val (.string (GeneratorMeta.ascii name))) state_projection).trans
      (admitted.mp ok).2.1
  rw [init]
  exact .missing

theorem Mirror.available (h : Mirror base w) (varName : Completions.Flow.variableName p.name = true)
    (ok : admits p.word = true) :
    Available base p := by
  refine ⟨h.table,ok,?_⟩
  have match_ := h.names p.name varName ok
  change Matches _ (readOwn base.val root.val (.string p.word)) at match_
  generalize e : readOwn base.val root.val (.string p.word) = r at match_
  generalize Completions.lookup p.name w.globals = cell at match_
  cases match_ with
  | missing => exact .inl rfl
  | written => exact .inr ⟨_,h.table,p.valid,e⟩


theorem Mirror.next (h : Mirror base w) (modern : Modern false w a obs t p)
    (frame : Surround base post p)
    (after : Current post p.word (.primitive (.number p.finalValue))) :
    Mirror post t := by
  refine ⟨after.table,?_⟩
  intro name variableName ok
  rw [modern.shared_globals variableName]
  by_cases same : p.name = name
  · subst name
    rw [p.final_counter]
    change Matches _ (readOwn post.val root.val (.string p.word))
    rw [after.found]
    exact .written _
  · have different : Objects.Key.string (GeneratorMeta.ascii name) ≠ .string p.word :=
      fun eq => same (Persistent.label_injective (Objects.Key.string.inj eq.symm))
    rw [p.other _ same,input_globals variableName,frame.other _ different]
    exact h.names name variableName ok

def Ready (strict : Bool) (base : St) (w : World) : Prop :=
  if strict then ∃ n, FreshEval base (Global.entry true) n else Mirror base w

theorem Ready.initial (strict : Bool) : Ready strict F.state_initial_0 {} := by
  cases strict
  · exact Mirror.initialGlobal
  · exact ⟨1,strictRoot⟩

theorem Ready.step (initial : Ready strict base w)
    (modern : Modern strict w a obs t p) (ok : admits p.word = true)
    (bridge : Projects (Execution.Derives cfg)) :
    ∃ file st post, Work cfg strict base p file st post ∧
      Change base p post strict (presentAt strict w p) ∧ Ready strict post t := by
  cases strict with
  | true =>
    obtain ⟨n,root⟩ : ∃ n, FreshEval base (Global.entry true) n := initial
    obtain ⟨file,st,post,work,edit⟩ := p.isolated bridge root
    refine ⟨file,st,post,work,edit,?_⟩
    cases edit with
    | isolated _ next => exact ⟨_,next⟩
  | false =>
    have mirror : Mirror base w := initial
    obtain ⟨file,st,post,work,edit⟩ := (mirror.available modern.counter ok).shared bridge
    have observed : presentAt false w p =
        (readOwn base.val root.val (.string p.word)).isSome :=
      (mirror.names p.name modern.counter ok).presence
    rw [observed]
    refine ⟨file,st,post,work,edit,?_⟩
    cases edit with
    | shared _ frame after => exact mirror.next modern frame after

end JsProof.JSCert.Typed.Invariant.Script.Comparison.Tried
