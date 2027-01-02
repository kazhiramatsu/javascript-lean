import JModelYieldCommandVisits
import JModelPipeline

/-!
The receipt includes declaration instantiation, all assertions and every request response. An unexercised or unobserved generator cannot pass this client.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.Delegation
open Test262
open YieldDelegate (Query Response Event Phase Host Receipt)
open Flow (Runs Visits)

open YieldDelegate (Memory Entry observed)

def check (xs : List Entry) : VM (List Entry) :=
  if observed xs then .done xs else .blocked "missing request or assertion"

def script (p : YieldDelegate.Program) := (series p.commands).bind check

def Checked (p : YieldDelegate.Program) (h : Memory) (xs : List Entry) (t : Memory) :=
  p.initial = some h ∧ Flow.VM.Trace (expand YieldDelegate.host)
    (Flow.VM.start (script p) h) (Flow.VM.start (.done xs) t)

variable {p : YieldDelegate.Program} {h t : Memory} {xs : List Entry}

theorem check_iff {sys : Flow.System Memory Query Response} :
    Runs sys (script p) h xs t ↔ Runs sys (series p.commands) h xs t ∧ observed xs = true := by
  rw [script,Runs.bind_iff]
  constructor
  · rintro ⟨ys,u,run,last⟩
    unfold check at last
    cases hit : observed ys with
    | false => rw [hit] at last; cases last
    | true => rw [hit] at last; cases last; exact ⟨run,hit⟩
  · rintro ⟨run,ok⟩
    exact ⟨_,_,run,by rw [check,ite_eq_left ok]; exact .done⟩

theorem checked_iff : Checked p h xs t ↔
    p.initial = some h ∧ YieldDelegate.Ran h p.commands (xs,t) ∧ observed xs = true := by
  rw [Checked,Flow.VM.execution_iff,check_iff,run_iff]

theorem permit (ok : Checked p h xs t) (allowed : Query → Prop) :
    Runs (policy allowed) (script p) h xs t ↔ ∀ q ∈ xs.flatMap queries, allowed q := by
  obtain ⟨_,run,seen⟩ := checked_iff.mp ok
  rw [check_iff,policy_iff,and_iff_right run,and_iff_left seen]

theorem unique {u v : Memory} {ys : List Entry} (x : Checked p h xs t) (y : Checked p u ys v) :
    h = u ∧ xs = ys ∧ t = v := by
  obtain rfl := Option.some.inj (x.1.symm.trans y.1)
  exact ⟨rfl,(Flow.VM.execution_iff.mp x.2).deterministic (Flow.VM.execution_iff.mp y.2)⟩

def AcceptedScript (p : YieldDelegate.Program) := ∃ h xs t, Checked p h xs t

theorem success : AcceptedScript p ↔ p.Success := by
  constructor
  · rintro ⟨h,xs,t,ok⟩
    exact ⟨h,(xs,t),checked_iff.mp ok⟩
  · rintro ⟨h,⟨xs,t⟩,ok⟩
    exact ⟨h,xs,t,checked_iff.mpr ok⟩

theorem decided : p.check = true ↔ AcceptedScript p :=
  YieldDelegate.check_iff.trans success.symm

theorem file {W Q R : Type} {sys : Flow.System W Q R} {w : W} {strict : Bool} {src : String} :
    YieldDelegate.Pass strict src ↔ Accepted sys w YieldDelegate.lexAll YieldDelegate.parse strict src
      AcceptedScript := by
  rw [accepted_iff]
  exact exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl success.symm)

end JsProof.JSCert.Registered.Delegation
