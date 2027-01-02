import FlowClassRegExpArguments
import FlowClassRegExpConstruction
import FlowClassStringFlagGetter

/-! Evaluate both arguments from left to right, before IsRegExp.
    Preserve every installed conversion closure for the constructor. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCoercion.CoerceFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open Values (Text Datum)
open PrimitiveHome (key)
open RegExpIterator (globalId)
open RegExpMatch.AccessFlow (check_effect checked path path_effect resolves)
open StringScripts (World State proto)
open StringScripts.StringFlow (V Code OutcomeCode allocate body body_effect fire fires basic basic_effect)
open StringSplitOrder (Methods)
open StringSplitOrder.OrderFlow (literal literal_iff source source_iff)

open RegExpMatchAll (Matcher)
open StringMatchIterator (speciesGetter)

def native (scope : StringFlags.Scope) : Flow.OrdinaryAccess.Dispatcher State Empty Empty :=
  fun i recv args => if i = speciesGetter then .done (.normal recv)
    else StringFlags.FlagFlow.handler scope i recv args

theorem native_iff (scope) :
    Flow.OrdinaryAccess.Dispatches machine (native scope) (StringMatchIterator.native scope) := by
  intro id recv args h out t
  dsimp only [native,StringMatchIterator.native]
  by_cases eq : id = speciesGetter
  · rw [ite_eq_left eq,ite_eq_left eq]
    exact Flow.Effect.Implements.done _
  rw [ite_eq_right eq,ite_eq_right eq]
  exact StringFlags.FlagFlow.handles scope id recv args

def methods (ms : Methods) : Flow.PatternConstruction.Methods State :=
  ⟨StringSplitOrder.OrderFlow.strings ms,native {},fire⟩

theorem models (ms) : Flow.PatternConstruction.Models (methods ms) (ops ms) :=
  ⟨StringSplitOrder.OrderFlow.string_models ms,native_iff {},fires⟩

def preparePlan (x : Invocation) : Code Entry :=
  (path available).bind fun _ =>
  (argument [] x.pattern).bind fun a =>
  (argument a.2 x.flags).bind fun b => .read fun h =>
    .done ⟨a.1,b.1,h,b.2⟩

theorem prepared_iff {x a t} :
    Runs machine (preparePlan x) (initial x) a t ↔ Prepared x a ∧ a.heap = t := by
  constructor
  · intro ran
    obtain ⟨_,_,head,tail⟩ := Runs.bind_iff.mp ran
    obtain ⟨found,rfl⟩ := (path_effect ..).run.mp head
    obtain ⟨⟨p,ms⟩,h,left,right⟩ := Runs.bind_iff.mp tail
    obtain ⟨⟨f,more⟩,_,flag,read⟩ := Runs.bind_iff.mp right
    rw [Runs.read_iff] at read
    cases read
    exact ⟨⟨resolves.mp found,h,ms,argument_iff.mp left,argument_iff.mp flag⟩,rfl⟩
  rintro ⟨⟨found,h,ms,left,right⟩,rfl⟩
  exact .bind ((path_effect ..).run.mpr ⟨resolves.mpr found,rfl⟩)
    (.bind (argument_iff.mpr left) (.bind (argument_iff.mpr right) (.read .done)))

def enter (a : Entry) : OutcomeCode Matcher :=
  Flow.PatternConstruction.invoke (methods a.methods) (ops a.methods)
    syntaxPrototype a.pattern a.flags

theorem entered_iff {a out t} :
    Runs machine (enter a) a.heap out t ↔ Entered a (out,t) :=
  (Flow.PatternConstruction.invoke_iff (models a.methods) _ _ _).trans entered

def construct (x : Invocation) := (preparePlan x).bind enter

theorem construct_iff {x out t} :
    Runs machine (construct x) (initial x) out t ↔
      ∃ a, Prepared x a ∧ Entered a (out,t) := by
  rw [construct,Runs.bind_iff]
  constructor
  · rintro ⟨a,_,first,second⟩
    obtain ⟨ready,rfl⟩ := prepared_iff.mp first
    exact ⟨a,ready,entered_iff.mp second⟩
  rintro ⟨a,ready,done⟩
  exact ⟨a,_,prepared_iff.mpr ⟨ready,rfl⟩,entered_iff.mpr done⟩

theorem bypassed {A : Type} {x e t} (thrown : Runs machine (construct x) (initial x) (.throwValue e) t)
    (k : Matcher → OutcomeCode A) :
    Runs machine (Flow.ObjectEffect.next (construct x) k) (initial x) (.throwValue e) t :=
  .bind thrown .done

end JsProof.Test262.RegExpCoercion.CoerceFlow
