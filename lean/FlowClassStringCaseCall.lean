import FlowClassStringCaseTransform
import FlowClassStringLoan
import Test262StringCaseLegacy
import Test262StringLocaleLegacy

/-! Use the resolved method on the evaluated receiver. In the
    locale branch, the result must also hold for every host engine
    satisfying the explicit observation contract. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringCaseLegacy.CaseFlow
open Objects
open Flow.Linear (effect sequence machine expectTrue Confirms)
open StringScripts (World)
open StringScripts.StringFlow (Code V)
open StringCalls.ArgumentFlow (input input_effect methods models)
open StringMethodLoan (Resolved)
open StringMethodLoan.LoanFlow (resolve resolve_iff borrow borrow_iff register register_iff)
open Strings.Casing (Direction)
open Strings.LocaleCase (admitted)
open Flow.UnicodeSchedule (applyCase allPoints)
open Values (Text)

def target (localized : Bool) (d : Direction) :=
  if localized then StringLocale.site d else site d

def domain (localized : Bool) := if localized then admitted else allPoints

def invokePlan (localized : Bool) (c : Invocation) : Code Text :=
  (input c.base).bind fun v =>
  (resolve (target localized c.direction) v).bind fun _ =>
  (applyCase methods StringCalls.ops (domain localized) c.direction v).bind fun
    | .ok s => .done s
    | .error _ => .blocked "unexpected casing error"

def Converted (localized : Bool) (d : Direction) (v : V) (u : World) (s : Text) (z : World) :=
  if localized then
    Strings.LocaleCase.Normal admitted d StringCalls.ops u v s z ∧
      ∀ eng, Strings.LocaleCase.Observed eng →
        Strings.LocaleCase.execute eng d StringCalls.ops u v = some (.ok s,z)
  else Strings.Casing.Normal d StringCalls.ops u v s z

theorem conversion_iff {localized d v u s z} :
    Flow.Runs machine (applyCase methods StringCalls.ops (domain localized) d v) u (.ok s) z ↔
      Converted localized d v u s z := by
  cases localized
  · exact Flow.UnicodeSchedule.case_iff models
  · exact Flow.UnicodeSchedule.locale_iff models

def Called (localized : Bool) (h : World) (c : Invocation) (s : Text) (z : World) :=
  ∃ v t u, c.base.eval h = some (v,t) ∧ Resolved (target localized c.direction) t v u ∧
    Converted localized c.direction v u s z

theorem invoke_iff {localized h c s z} :
    Flow.Runs machine (invokePlan localized c) h s z ↔ Called localized h c s z := by
  rw [invokePlan,Flow.Linear.joined]
  constructor
  · rintro ⟨v,t,left,rest⟩
    obtain ⟨_,u,meth,tail⟩ := Flow.Runs.bind_iff.mp rest
    obtain ⟨(_|_),_,done,finish⟩ := Flow.Runs.bind_iff.mp tail <;> cases finish
    rw [input_effect] at left
    exact ⟨v,t,u,left,resolve_iff.mp meth,conversion_iff.mp done⟩
  rintro ⟨v,t,u,left,meth,converted⟩
  exact ⟨v,t,(input_effect ..).trans left,.bind (resolve_iff.mpr meth)
    (.bind (conversion_iff.mpr converted) .done)⟩

theorem plain {h c s z} : Flow.Runs machine (invokePlan false c) h s z ↔ Invoked h c s z :=
  invoke_iff

theorem localized {h c s z} :
    Flow.Runs machine (invokePlan true c) h s z ↔ StringLocaleLegacy.Invoked h c s z :=
  invoke_iff

end JsProof.Test262.StringCaseLegacy.CaseFlow
