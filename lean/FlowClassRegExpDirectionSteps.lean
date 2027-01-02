import FlowClassRegExpDirectionAction

/-! State-threaded script execution. Only comparison statements can
    consume a suffix witness. The empty witness fixes every allocation. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpDirectionalVar.BindingFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine fetch insist expectTrue Confirms)
open StringScripts (World getter)
open StringScripts.StringFlow (V Code)
open RegExpIterator (globalId)
open PrimitiveHome (key)
open RegExpDirectional (Expected)
open RegExpDirectional.DirectionFlow (create create_iff exec exec_iff send send_iff
  exact_exec exact_send inspectPlan inspect_iff inspect_exact)
open StringBoundGlobal

def body (exactSlot : Bool) : Program → List (List Object) → Command Unit
  | [],_ => .done ()
  | .init n v::xs,tails =>
    (publish n v).bind fun _ => body exactSlot xs tails
  | .test n a wanted::xs,tails =>
    (test exactSlot (tails.headD []) n a wanted).bind fun _ => body exactSlot xs tails.tail

theorem body_iff {p e g} :
    (∃ tails, Runs machine (body false p tails) e () g) ↔ RegExpDirectionalVar.Trace e p g := by
  constructor
  · rintro ⟨tails,ran⟩
    induction p generalizing e tails with
    | nil => rw [body] at ran; cases ran; exact .done
    | cons stmt rest ih =>
      cases stmt with
      | init =>
        obtain ⟨_,_,first,next⟩ := Runs.bind_iff.mp ran
        exact .init (publish_iff.mp first) (ih _ next)
      | test =>
        obtain ⟨_,_,first,next⟩ := Runs.bind_iff.mp ran
        exact .test (test_iff.mp ⟨_,first⟩) (ih _ next)
  intro events
  induction events with
  | done => exact ⟨[],.done⟩
  | init hit _ ih =>
    obtain ⟨tails,rest⟩ := ih
    exact ⟨tails,.bind (publish_iff.mpr hit) rest⟩
  | test hit _ ih =>
    obtain ⟨tails,rest⟩ := ih
    obtain ⟨extra,pass⟩ := test_iff.mpr hit
    exact ⟨extra::tails,.bind pass rest⟩

theorem body_exact {p e g} :
    Runs machine (body true p []) e () g ↔ run e p = some g := by
  induction p generalizing e with
  | nil =>
    rw [body,run]
    constructor <;> intro done <;> cases done <;> constructor
  | cons stmt rest ih =>
    cases stmt with
    | init =>
      rw [body,run,Runs.bind_iff,Option.bind_eq_bind,Assign.bind_some_iff]
      exact ⟨fun ⟨_,_,head,tail⟩ => ⟨_,publish_exact.mpr (publish_iff.mp head),ih.mp tail⟩,
        fun ⟨_,head,tail⟩ => ⟨(),_,publish_iff.mpr (publish_exact.mp head),ih.mpr tail⟩⟩
    | test =>
      rw [body,run,Runs.bind_iff,Option.bind_eq_bind,Assign.bind_some_iff]
      exact ⟨fun ⟨_,_,head,tail⟩ => ⟨_,test_exact.mp head,ih.mp tail⟩,
        fun ⟨_,head,tail⟩ => ⟨(),_,test_exact.mpr head,ih.mpr tail⟩⟩

theorem twice {e u w name s t first second}
    (one : Runs machine (test true [] name (.exec s) first) e () u)
    (two : Runs machine (test true [] name (.exec t) second) u () w) :
    ∃ p x r v q z, Observed e name (.pattern p x) ∧ Observed u name (.pattern p x) ∧
      Runs machine (exec x p.rule s) e.heap r v ∧ Runs machine (inspectPlan [] r first) v () u.heap ∧
      Runs machine (exec x p.rule t) u.heap q z ∧ Runs machine (inspectPlan [] q second) z () w.heap := by
  have firstRun := test_exact.mp one
  have secondRun := test_exact.mp two
  obtain ⟨p,x,r,v,q,z,read,again,firstCall,_,secondCall,_⟩ :=
    repeated (executed firstRun) (executed secondRun)
  have checked {e u : Env} {s g r h} (seen : Observed e name (.pattern p x))
      (ok : RegExpDirectional.Direct x p.rule s e.heap r h)
      (run : execute e name (.exec s) g = some u) :
      Runs machine (inspectPlan [] r g) h () u.heap := by
    obtain ⟨v,get,more⟩ := Assign.bind_some_iff.mp run
    cases Option.some.inj ((observed get).1.symm.trans seen.1)
    obtain ⟨⟨value,mid⟩,call,rest⟩ := Assign.bind_some_iff.mp more
    cases action_exact.mp call with
    | exec _ hit =>
      cases Option.some.inj ((exact_exec.mpr hit).symm.trans (exact_exec.mpr ok))
      obtain ⟨_,check,done⟩ := Assign.bind_some_iff.mp rest
      cases done
      exact inspect_exact.mpr check
  exact ⟨p,x,r,v,q,z,read,again,exec_iff.mpr firstCall,checked read firstCall firstRun,
    exec_iff.mpr secondCall,checked again secondCall secondRun⟩

end JsProof.Test262.RegExpDirectionalVar.BindingFlow
