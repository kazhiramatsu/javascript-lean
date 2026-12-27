import Test262DataViewDirectRead
import Test262DataViewDirectRules

/-! A complete accepted Script determines every event, including
the state after each call. Each recorded comparison has identical
actual and expected values, with SameValue number semantics. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.DataViewDirect
open Objects DataViews Construction
open DataViewBytes (World)

variable {h t : World} {item : Statement} {event : Event} {p : Program} {trace : List Event}

theorem Step.observed (step : Step h (.check what expected) event t) :
    ∃ x, what.eval h.scope = some x ∧ expected.eval h.scope = some x ∧
      event = .same x ∧ t = h := by
  cases step with
  | same got want => exact ⟨_,got,want,rfl,rfl⟩

theorem Step.installed (step : Step h (.view name declare r) event t) :
    ∃ args v u, r.resolve h = some args ∧ Succeeded args r.construct v u ∧
    event = .created name v ∧ DataViewTable.slots t.scope.heap v.created.object = some v.slot ∧
    v.created.prototype = prototype ∧ args.object = .object v.slot.buffer := by
  cases step with
  | constructed _ resolved ok =>
    exact ⟨_,_,_,resolved,ok,rfl,ok.materialized.2.1,ok.identity.2,ok.source.1⟩

theorem Step.error (step : Step h (.abrupt err r) event t) :
    ∃ args fault, r.resolve h = some args ∧
      Constructs (args.input r.construct) fresh args.scope (.error fault,t.scope) ∧
      event = .caught fault ∧ err.accepts t.scope fault = true := by
  cases step with
  | caught found ok yes => exact ⟨_,_,found,ok,rfl,yes⟩

def entry : List α → Nat → Option α
  | [],_ => none
  | x :: _,0 => some x
  | _ :: xs,i+1 => entry xs i

theorem Runs.each (done : Runs h p trace t) {i : Nat} {s : Statement} (hit : entry p i = some s) :
    ∃ before e after, entry trace i = some e ∧ Step before s e after := by
  induction done generalizing i with
  | nil => cases hit
  | cons first _ ih =>
    cases i with
    | zero => cases hit;exact ⟨_,_,_,rfl,first⟩
    | succ i => exact ih (i := i) hit

structure Verified (p : Program) : Prop where
  observed : p.any observes = true
  all : ∃ trace t, Runs initial p trace t

theorem verified_iff : check p = true ↔ Verified p := by
  rw [check,Bool.and_eq_true]
  constructor
  · rintro ⟨tested,ok⟩
    cases result : run initial p with
    | none => rw [result] at ok;cases ok
    | some pair =>
      cases pair with
      | mk trace t => exact ⟨tested,trace,t,run_iff.mp result⟩
  · intro done
    obtain ⟨_,_,runs⟩ := done.all
    rw [run_iff.mpr runs]
    exact ⟨done.observed,rfl⟩

theorem Verified.complete (ok : Verified p) :
    ∃ events last, Runs initial p events last ∧ events.length = p.length ∧
      (∀ ys t, Runs initial p ys t → ys = events ∧ t = last) ∧
      ∀ (i : Nat) s, entry p i = some s → ∃ h e u, entry events i = some e ∧ Step h s e u := by
  obtain ⟨trace,t,run⟩ := ok.all
  exact ⟨trace,t,run,run.count,fun _ _ other => other.unique run,fun _ _ hit => run.each hit⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (DataViewNumericScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Verified p

theorem pass_cut {src header body a b : String} {ts : Lex.Tokens}
    {program : Program} (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : DataViewNumericScan.lexCut a b body = .ok ts) (parsed : parse ts = some program)
    (ok : check program = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨a,b,ts,program,lexedWith _ bind comment tokens strict,parsed,verified_iff.mp ok⟩

end JsProof.Test262.DataViewDirect
