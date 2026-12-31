import Test262TemporalIntervalCheck

/-!
Declare all lexical names before execution. Hoist the duration var once and prove that each lexical initialization preserves its global property.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalInterval
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Civil
open TemporalMerge (Params Calendars At)
open TemporalBoundary (Span Start)
open TemporalDay (Extension same grow Initialized bound Pending)
open GeneratorMeta (key V str)
open Civil.Shift (Amount)
open TopLevel (Env)
open TemporalMove (Context Store State storedDate Operand)
open TemporalDistance (Call method compute Host Live)
open TemporalLex (Tokens take string)
open TemporalChain (Global Write)
variable {S : Type} {r : Host} {c : Context} {st last : Store} {e f : Env}
  {w t u : World S} {a b : Calendars} {x : Binding} {xs : List Action}
  {i j : ObjectId} {v : DateValue} {k : Key} {strict : Bool} {d : Amount}
  {call : Call} {mode : Save}

def Prepared (strict : Bool) (xs : List Action) (target : Object) (f : Env) :=
  ∃ e, TemporalDay.Declare (.script strict) ⟨target,[]⟩ (names xs) e ∧
    TemporalChain.Declare strict e [scratch] f

def Scope (e : Env) (xs : List Action) :=
  Pending e (names xs) ∧ Global e scratch

def Allowed (target : Object) := target.extensible = true ∧ target.own scratch = none

theorem setup (strict : Bool) (target : Object) (ok : separated xs) (room : Allowed target) :
    ∃ f, Prepared strict xs target f ∧ Scope f xs := by
  obtain ⟨namesOk,_⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨free,unique⟩ := Bool.and_eq_true_iff.mp namesOk
  obtain ⟨e,decl,p,_,same⟩ := TemporalDay.declare (.script strict) (ks := names xs)
    (e := ⟨target,[]⟩) unique (fun _ _ => rfl)
  have nil := TemporalBoundary.declareOther (q := scratch) decl (of_decide_eq_true free)
  have same : e.target = target := same
  obtain ⟨ext,openSlot⟩ := room
  rw [← same] at ext openSlot
  obtain ⟨f,h,cells,locals,_⟩ := TemporalChain.declare (e := e) (ks := [scratch]) strict
    (by decide) ext (by
      intro k hk
      cases hk with
      | head => exact ⟨nil,openSlot⟩
      | tail _ t => cases t)
  refine ⟨f,⟨e,decl,h⟩,⟨p.fresh,?_⟩,cells _ List.mem_cons_self⟩
  intro q hq
  unfold TemporalDay.found
  rw [locals]
  exact p.waiting _ hq

theorem globalAfterInit {ks : List Key} {arg : V} (global : Global e scratch)
    (wait : Pending e (k::ks)) (init : Initialized (.script strict) e k arg f) :
    Global f scratch := by
  have ne : scratch ≠ k := by
    intro eq
    have no := global.1
    rw [eq] at no
    have held := wait.waiting _ List.mem_cons_self
    unfold TemporalDay.found at held
    rw [no] at held
    cases held
  have trace : TemporalBoundary.Init strict e [(k,arg)] f := .more init .done
  have kept := TemporalBoundary.initOther (q := scratch) trace (by
    intro h
    cases h with
    | head => exact ne rfl
    | tail _ t => cases t)
  exact ⟨kept.trans global.1,init.target.symm ▸ global.2⟩

end JsProof.Test262.TemporalInterval
