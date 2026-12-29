import Test262TemporalMovePair
import Test262TemporalBoundaryNames

/-!
Lexical bindings are instantiated before any statement. The one
mutable variable, if present, is hoisted into the Script's global
object. Initializing a lexical binding preserves that global cell.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMove
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params Expected Calendars At OptionAt)
open TemporalBoundary (Host Live Start Span)
open TemporalDay (Extension same grow)
open GeneratorMeta (key V str)
open Civil.Shift (Amount)

open TopLevel (Env Goal)
open TemporalDay (bound Pending Initialized)
variable {S : Type} {r : Host} {c : Context} {st : Store} {e f : Env} {w t u : World S}
  {a b h : Calendars} {x : Start} {d : Amount} {i j : ObjectId} {v z : DateValue}
  {k : Key} {g : Goal} {arg : V} {item : Item}
open TemporalChain (Global Write)
variable {strict : Bool} {ks : List Key}

theorem globalAfterInit (global : Global e scratch)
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

theorem State.locals (s : State r c st e w a) {other : Store}
    (eq : other.refs = st.refs) (held : ∀ {q y}, bound e q y → bound f q y) :
    State r c other f w a := by
  refine ⟨s.live,?_⟩
  intro q y hit
  rw [eq] at hit
  obtain ⟨z,read,val⟩ := s.prior hit
  exact ⟨z,held read,val⟩

def Scope (st : Store) (e : Env) (xs : List Statement) :=
  Pending e (names xs) ∧ (st.slot = .variableCell ∨ hoist xs = true → Global e scratch)

def Prepared (strict : Bool) (xs : List Statement) (target : Object) (f : Env) :=
  ∃ e, TemporalDay.Declare (.script strict) ⟨target,[]⟩ (names xs) e ∧
    TemporalChain.Declare strict e (globals xs) f

theorem setup (strict : Bool) (target : Object) {xs : List Statement}
    (ok : separated xs) (room : hoist xs → target.extensible ∧ target.own scratch = none) :
    ∃ f, Prepared strict xs target f ∧ Scope {} f xs := by
  unfold separated globals at ok
  cases hv : hoist xs with
  | false =>
    rw [hv] at ok
    obtain ⟨e,decl,p,_,_⟩ := TemporalDay.declare (.script strict) (ks := names xs)
      (e := ⟨target,[]⟩) ok (fun _ _ => rfl)
    have blank : globals xs = [] := by rw [globals,hv];rfl
    refine ⟨e,⟨e,decl,blank.symm ▸ TemporalChain.Declare.done⟩,p,?_⟩
    rintro (bad|bad)
    · cases bad
    · rw [hv] at bad;contradiction
  | true =>
    rw [hv] at ok
    change TemporalDay.unique (scratch :: names xs) at ok
    obtain ⟨free,unique⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨e,decl,p,_,same⟩ := TemporalDay.declare (.script strict) (ks := names xs)
      (e := ⟨target,[]⟩) unique (fun _ _ => rfl)
    have nil := TemporalBoundary.declareOther (q := scratch) decl (of_decide_eq_true free)
    have same : e.target = target := same
    obtain ⟨ext,openSlot⟩ := room hv
    rw [← same] at ext openSlot
    obtain ⟨f,h,cells,locals,_⟩ := TemporalChain.declare (e := e) (ks := [scratch]) strict
      (by decide) ext (by
        intro k hk
        cases hk with
        | head => exact ⟨nil,openSlot⟩
        | tail _ t => cases t)
    have one : globals xs = [scratch] := by rw [globals,hv];rfl
    refine ⟨f,⟨e,decl,one.symm ▸ h⟩,⟨p.fresh,?_⟩,fun _ => cells _ List.mem_cons_self⟩
    intro q hq
    unfold TemporalDay.found
    rw [locals]
    exact p.waiting _ hq

end JsProof.Test262.TemporalMove
