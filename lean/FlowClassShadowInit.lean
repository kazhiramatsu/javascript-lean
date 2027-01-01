import FlowClassEventsMap
import FlowClassRetarget
import FlowClassLinearScope
import FlowClassLinearFallback
import FlowClassSearchBind
import FlowDescriptorsStatement
import Test262ArrayShadow

/-! Compile an Array.prototype test in the shared descriptor realm. Each
    elision consumes one position. Literals allocate their own data properties
    without using the ordinary assignment path through a prototype setter. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayShadow.ShadowFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open Flow.RequestFree (embed)
open DescriptorScripts (V Store State Scalar Action)
abbrev Code := Flow.Linear.Code Store

def cell (x : Option Scalar) : Code (Option V) :=
  fetch (DescriptorScripts.arrayCell x) .done

theorem cells (xs h) : Reads h (Flow.Events.compile cell xs)
    (xs.mapM DescriptorScripts.arrayCell) := by
  apply Flow.Linear.Query.mapped_reads
  intro x
  rw [cell]
  cases DescriptorScripts.arrayCell x <;> rfl

def array (name : String) (xs : List (Option Scalar)) : Code (Objects.Completion V) :=
  (Flow.Events.compile cell xs).bind fun values =>
  fetch (Arrays.literal (some arrayProto) values) fun obj =>
  (emit fun h => h.allocate obj).bind fun i =>
  .read fun t => .write {t with extra := {t.extra with arrays := i :: t.extra.arrays}}
    (.read fun u => .write (DescriptorScripts.bindName u name (.object i)) (.done (.normal .undef)))

theorem array_effect (name xs h) :
    effect (array name xs) h = dispatch false h (.declare name (.array xs)) := by
  rw [array,dispatch,init,sequence,cells]
  cases xs.mapM DescriptorScripts.arrayCell with
  | none => rfl
  | some values =>
    dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
    cases Arrays.literal (some arrayProto) values <;> rfl

def record (name : String) (e : Term) : Code (Objects.Completion V) :=
  (embed (Descriptors.expr e)).bind fun
  | .normal v => .read fun t => .write (DescriptorScripts.bindName t name v) (.done (.normal .undef))
  | _ => .blocked "record creation"

theorem expression_effect (e h) :
    effect (embed (Descriptors.expr e)) h = DescriptorScripts.eval h e :=
  Flow.Linear.effect_of_implements
    (fun {_ _ _} => Flow.RequestFree.runs_iff.trans
      (Descriptors.expr_matches (sys := Descriptors.isolated) e)) h

theorem record_effect (name e h) :
    effect (record name e) h = dispatch false h (.declare name (.record e)) := by
  rw [record,sequence,expression_effect,dispatch,init,DescriptorScripts.checkValue]
  cases DescriptorScripts.eval h e with
  | none => rfl
  | some pair => rcases pair with ⟨(_|_|_),_⟩ <;> rfl

def perform (strict : Bool) : Command → Code (Objects.Completion V)
  | .declare name (.array xs) => array name xs
  | .declare name (.record e) => record name e
  | .act a => embed (Descriptors.action strict a)

theorem perform_effect (strict c h) : effect (perform strict c) h = dispatch strict h c := by
  cases c with
  | declare name rhs =>
    cases rhs with
    | array xs => exact array_effect name xs h
    | record e => exact record_effect name e h
  | act a =>
    rw [perform,dispatch]
    exact Flow.Linear.effect_of_implements
      (fun {_ _ _} => Flow.RequestFree.runs_iff.trans
        (Descriptors.action_matches (sys := Descriptors.isolated) strict a)) h

theorem performs {strict c h result t} :
    Runs machine (perform strict c) h result t ↔ Does strict h c (result,t) := by
  rw [Flow.Linear.runs_iff,perform_effect,dispatch_iff]

theorem child {strict h t name xs status parent}
    (hit : h.node arrayProto = some parent)
    (ran : Runs machine (perform strict (.declare name (.array xs))) h status t) :
    status = .normal .undef ∧ t.node arrayProto = some parent ∧
      DescriptorScripts.lookup t name = some (.object h.nodes.length) ∧
      h.nodes.length ≠ arrayProto ∧ ∃ values o,
        xs.mapM DescriptorScripts.arrayCell = some values ∧
        Arrays.literal (some arrayProto) values = some o ∧ t.node h.nodes.length = some o := by
  cases performs.mp ran with
  | @array _ values obj _ parsed made =>
    obtain ⟨lookup,unchanged,fresh,apart⟩ := fresh_child hit name obj
    exact ⟨rfl,unchanged,lookup,apart,values,obj,parsed,made,fresh⟩

end JsProof.Test262.ArrayShadow.ShadowFlow
