import Test262StringCallbackLogObserve

/-! A complete comparison accounts for every callback. The heap
retains both the rest arrays and the pushed rows. Execute both Script
modes to check the global-this and undefined-this observations. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringCallbackLog
open Objects
open Values (Text)
open StringScripts (World)
open Strings.Functional (Executed)

structure Program where
  task : Task
  length : Nat
  result : Text
  rows : List Row
  deriving Repr, Lean.ToExpr

def ordered : Nat → List Row → Bool
  | _,[] => true
  | n,r :: tail => decide (r.index = n) && ordered (n+1) tail

def checkMode (strict : Bool) (p : Program) :=
  let a := p.task
  let lib := library strict a.replacement
  match prepare strict a with
  | none => false
  | some x =>
    match Strings.Functional.run lib.strings a.mode (job a.subject a.search) x.heap with
    | some ⟨.normal output,h,_⟩ =>
      decide (count h = p.length ∧ field h log Assign.lengthKey = some (number p.length) ∧
        output = p.result) &&
      match display h x.subject with
      | some (subject,u) => decide (subject = a.subject) && p.rows.all (row strict u subject)
      | none => false
    | _ => false

def check (p : Program) :=
  ordered 0 p.rows && decide (p.rows.length = p.length) && checkMode false p && checkMode true p

structure Successful (strict : Bool) (p : Program) (x : Ready)
    (is : List Nat) (h u : World) : Prop where
  prepared : Prepared strict p.task x
  dispatched : Strings.Replacement.Dispatched .es2025 (library strict p.task.replacement)
    (request p.task.mode x.subject x.query) x.realm ⟨.normal p.result,h,is⟩
  planned : Strings.Replacement.Matches p.task.subject p.task.search p.task.mode 0 is
  logged : RecordedAll strict p.task.subject p.task.search x.heap is h
  count : is.length = p.length
  size : Reads h log Assign.lengthKey (number p.length)
  display : Displayed h x.subject p.task.subject u
  assertions : ∀ r, r ∈ p.rows → RowMatched strict u p.task.subject r

theorem successful (ok : checkMode strict p = true) :
    ∃ x is h u, Successful strict p x is h u := by
  unfold checkMode at ok
  dsimp only at ok
  split at ok
  next => cases ok
  next x done =>
    split at ok
    next output h is ran =>
      obtain ⟨head,rest⟩ := (Bool.and_eq_true ..).mp ok
      obtain ⟨size,len,rfl⟩ := of_decide_eq_true head
      split at rest
      next subject u display =>
        rw [Bool.and_eq_true,decide_eq_true_eq] at rest
        obtain ⟨rfl,reported⟩ := rest
        have prior := prepared done
        have exec := Strings.Functional.run_iff.mp ran
        obtain ⟨sites,calls,_⟩ := exec.complete rfl
        have proof := entries prior.valid calls
        have count := proof.size
        rw [prior.empty,Nat.zero_add] at count
        exact ⟨x,is,h,u,prior,dispatched prior exec,sites,proof,count.symm.trans size,
          field_read len,displayed display,matched_all reported⟩
      next => cases rest
    next => cases ok

def Verified (p : Program) := ordered 0 p.rows = true ∧ p.rows.length = p.length ∧
  ∀ strict, ∃ x is h u, Successful strict p x is h u

theorem verified (ok : check p = true) : Verified p := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨ok.1.1.1,ok.1.1.2,?_⟩
  intro strict
  cases strict with
  | true => exact successful ok.2
  | false => exact successful ok.1.2

end JsProof.Test262.StringCallbackLog
