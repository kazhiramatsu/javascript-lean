import JModelArrayLiteralStatement
import JModelPipeline

/-! Complete script acceptance via a single VM trace. Decompose any
selected declaration and observe holes on that exact post-declaration
heap before executing the rest of the same program. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayLiteralVM
open Objects Test262
open Flow (Runs)
open Flow.Linear (machine effect fetch sequence require require_iff)
open Flow.Linear.Gate (receiving)
open Flow.Linear.Query (Reads)
open Objects.Arrays (Factory Contents Slots)
open Test262.LiteralScripts (Realm V Expression Base Statement factory)
open Test262.SearchScripts.SearchFlow (Code)
variable {h t : Realm} {i : ObjectId} {es : Contents} {ys : Slots}

open Test262.ArrayScripts (declare initial arrayProto)
variable {xs rest : List Statement} {s : Statement} {name : String}

def Trace (h : Realm) (xs : List Statement) (t : Realm) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (Flow.Series.compile command xs) h)
    (Flow.VM.start (.done ()) t)

theorem trace_iff : Trace h xs t ↔ LiteralScripts.Sequence h xs t :=
  (Flow.Linear.Commands.series_trace (walk:=LiteralScripts.execute) command_effect
    (fun _ => rfl) (fun _ _ _ => rfl) xs).trans (LiteralScripts.execute_iff h xs t)

theorem append : Trace h (xs ++ rest) t ↔ ∃ u, Trace h xs u ∧ Trace u rest t :=
  Flow.Series.trace_append

theorem select : Trace h (xs ++ s :: rest) t ↔
    ∃ u v, Trace h xs u ∧ Runs machine (command s) u () v ∧ Trace v rest t := by
  rw [append]
  constructor
  · rintro ⟨u,past,future⟩
    rw [Trace,Flow.VM.execution_iff,Flow.Series.cons] at future
    obtain ⟨v,run,more⟩ := future
    exact ⟨_,_,past,run,Flow.VM.execution_iff.mpr more⟩
  · rintro ⟨u,v,past,run,future⟩
    refine ⟨_,past,?_⟩
    rw [Trace,Flow.VM.execution_iff,Flow.Series.cons]
    exact ⟨_,run,Flow.VM.execution_iff.mp future⟩

theorem declaration (tr : Trace h (xs ++ .declare name es :: rest) t) :
    ∃ before j done, Trace h xs before ∧ Runs machine (create factory es) before j done ∧
      before.node j = none ∧ ArrayScripts.isArray done j = true ∧
      (∀ a o, before.node a = some o → done.node a = some o) ∧
      Trace (declare done name (.object j)) rest t ∧
      ∀ k obj v w e c, before.node arrayProto = some obj → k < Arrays.maxLength →
        obj.own (Assign.indexKey k) = some (.data v w e c) →
        ∃ u cells' o, Runs machine (cells factory es) (factory.reserve before) cells' u ∧
          done.node j = some o ∧ Arrays.lengthOf o = some (es.length,true) ∧
          o.own (Assign.indexKey k) = (Arrays.slot cells' k).map Descriptor.fresh ∧
          Runs machine (expr (.path (.localRef name) [Assign.indexKey k]))
            (declare done name (.object j)) ((Arrays.slot cells' k).getD v)
              (declare done name (.object j)) := by
  obtain ⟨before,after,past,run,future⟩ := select.mp tr
  obtain ⟨j,done,build,rfl⟩ := declared.mp run
  have made := created.mp build
  refine ⟨_,_,_,past,build,made.fresh,branded build,fun _ _ prior => made.frame prior,future,?_⟩
  intro k obj v w e c node small data
  obtain ⟨u,values,o,ran,found,len,own,read⟩ := declared_read build node small data name
  refine ⟨_,_,_,ran,found,len,own,?_⟩
  rw [Flow.Linear.runs_iff,expr_effect]
  exact read

def Checked (ss : List Statement) :=
  ss ≠ [] ∧ ss.any LiteralScripts.creates = true ∧ ss.any LiteralScripts.asserts = true ∧
    ∃ t, Trace initial ss t

theorem file {W Q R : Type} {sys : Flow.System W Q R} {first : W} {src : String} {strict : Bool} :
    LiteralScripts.Pass strict src ↔
    Accepted sys first LiteralScripts.lexAll LiteralScripts.parse strict src Checked := by
  rw [accepted_iff]
  exact ⟨fun ⟨ts,ss,lex,parse,ne,create,assert,_,run⟩ =>
    ⟨ts,ss,lex,parse,ne,create,assert,_,trace_iff.mpr run⟩,
    fun ⟨ts,ss,lex,parse,ne,create,assert,_,run⟩ =>
    ⟨ts,ss,lex,parse,ne,create,assert,_,trace_iff.mp run⟩⟩

end JsProof.JSCert.Registered.ArrayLiteralVM
