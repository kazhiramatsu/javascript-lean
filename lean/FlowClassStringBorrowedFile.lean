import FlowClassStringLoanSequence
import FlowClassStringLink
import Test262StringBorrowed

/-! A borrowed method keeps its original primitive or object receiver.
    The final position precondition applies to lastIndexOf alone. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringBorrowed.BorrowFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine)
open StringScripts (State World)
open StringCoercion.ScopeFlow (arguments arguments_iff)
open StringSplitOrder (ops)
open StringSplitOrder.OrderFlow (strings string_models)
open StringCalls (Method Room lastMethod hasRoom)
open StringCalls.CallFlow (room_iff)
open StringLoan.GuardFlow (Step Models)
open Values (Datum)

def accept (m : Method) (out : Strings.Trace State) : Flow.Linear.Code World Datum :=
  match out.result with
  | .normal d =>
    if m = lastMethod then Flow.Linear.insist (hasRoom out.events) (.done d)
    else .done d
  | _ => .blocked "abrupt borrowed method"

theorem accept_iff {m out h d t} :
    Runs machine (accept m out) h d t ↔
      out.result = .normal d ∧ (m = lastMethod → Room out.events) ∧ h = t := by
  constructor
  · intro ran
    unfold accept at ran
    split at ran
    next v normal =>
      by_cases same : m = lastMethod
      · rw [ite_eq_left same] at ran
        cases ok : hasRoom out.events with
        | false => rw [ok] at ran; cases ran
        | true =>
          rw [ok] at ran
          cases ran
          exact ⟨normal,fun _ => room_iff.mp ok,rfl⟩
      rw [ite_eq_right same] at ran
      cases ran
      exact ⟨normal,fun eq => False.elim (same eq),rfl⟩
    next => cases ran
  rintro ⟨eq,room,rfl⟩
  rw [accept,eq]
  dsimp only
  by_cases same : m = lastMethod
  · rw [ite_eq_left same,room_iff.mpr (room same)]
    exact .done
  rw [ite_eq_right same]
  exact .done

def step (m : Method) : Step := fun ms c =>
  (arguments (StringAbrupt.site m) c).bind fun a =>
    (Flow.StringPlan.compile (strings ms) (ops ms) (m.plan a.1 a.2)).bind (accept m)

theorem models (m : Method) : Models (step m) (Answer m) := by
  intro h ms c d t
  rw [step,Runs.bind_iff]
  constructor
  · rintro ⟨⟨r,vs⟩,start,ready,run⟩
    obtain ⟨⟨finish,after,log⟩,u,called,done⟩ := Runs.bind_iff.mp run
    obtain ⟨eq,room,rfl⟩ := accept_iff.mp done
    obtain ⟨exec,last⟩ := (Flow.StringPlan.run_iff (string_models _)).mp called
    change finish = _ at eq
    change after = _ at last
    subst finish after
    exact ⟨r,vs,start,log,arguments_iff.mp ready,exec,Strings.effects exec,room⟩
  rintro ⟨r,vs,start,log,ready,exec,_,room⟩
  exact ⟨(r,vs),start,arguments_iff.mpr ready,.bind
    ((Flow.StringPlan.run_iff (string_models _)).mpr ⟨exec,rfl⟩)
    (accept_iff.mpr ⟨rfl,room,rfl⟩)⟩

def Complete (p : Program) :=
  let m := p.method
  Properties.Method.mk ["String","prototype"] m.name m.name m.arity ∈ Properties.standard "String" ∧
    StringLoan.GuardFlow.Complete (StringAbrupt.site m) StringCalls.initial (step m) p.guards

theorem complete_iff {p} : Complete p ↔ Verified p :=
  and_congr_right (fun _ => StringLoan.GuardFlow.complete_iff (models p.method))

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (TypedArrayConversionScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ StringBorrowed.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.StringBorrowed.BorrowFlow
