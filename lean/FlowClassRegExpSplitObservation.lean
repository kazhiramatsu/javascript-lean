import FlowClassRegExpSplitApply

/-! The script assertions inspect the result object and then the live
    callback bindings without further changes to the state. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpSplitDynamic.SplitFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch insist expectTrue Confirms)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving changed)
open Flow.Linear.Commands (receipt)
open StringScripts (World State proto)
open StringScripts.StringFlow (V Code OutcomeCode fire fires allocate raise)
open RegExpClosures (write localVar read_back)
open RegExpMatch.AccessFlow (path path_effect resolves)
open Values (Text Datum)

open RegExpSplitBorrow.BorrowFlow (request request_iff)

theorem observed {e out t} (ok : RegExpParts.Observed e out t) :
    RegExpParts.inspect e out = some t := by
  cases ok with
  | failed seen | ignored seen => exact RegExpProtocol.ProtocolFlow.inspected seen
  | @array i t goals valid each =>
    have yes := (RegExpItems.ItemFlow.goals_effect i goals t).run.mp
      ((RegExpItems.ItemFlow.goals_iff valid).mpr ⟨each,rfl⟩)
    rw [RegExpParts.inspect,ite_eq_left (Bool.and_eq_true_iff.mpr
      ⟨RegExpItems.ItemFlow.present valid,yes.1⟩)]

theorem executed_request {s r h t} :
    Runs machine (request (table s) s.ops s.i r) h () t ↔
      RegExpSplitBorrow.run s.ops h s.i r = some t := by
  rw [request_iff (table_valid s) rfl]
  refine ⟨?_,RegExpSplitBorrow.ran rfl⟩
  rintro ⟨access,out,hit,seen⟩
  rw [RegExpSplitBorrow.run,ite_eq_left (resolves.mpr access),
    RegExpSplit.run_iff.mpr hit]
  exact observed seen

def assertLocal (c : Check) : Code Unit := .read fun h =>
  fetch (localVar h c.1) fun
  | .primitive d => expectTrue (Harness.same d c.2)
  | _ => .blocked "expected primitive callback state"

theorem assertion (c h) : Confirms h (assertLocal c) (agrees h c) := by
  rw [Confirms,assertLocal,effect,agrees]
  rcases localVar h c.1 with _|(_|_|_) <;> try rfl
  exact Confirms.test ..

def assertAll : List Check → Code Unit
  | [] => .done ()
  | c :: cs => (assertLocal c).bind fun _ => assertAll cs

theorem asserted (cs h) : Confirms h (assertAll cs) (cs.all (agrees h)) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => exact (assertion c h).conj ih

theorem assertions_iff {cs h t} :
    Runs machine (assertAll cs) h () t ↔ (∀ c ∈ cs, Agrees h c) ∧ t = h := by
  rw [(asserted ..).run]
  refine ⟨fun ⟨ok,r⟩ => ⟨every ok,r⟩,?_⟩
  rintro ⟨all,rfl⟩
  refine ⟨?_,rfl⟩
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨d,read,same⟩ := all c (.head _)
    refine Bool.and_eq_true_iff.mpr ⟨?_,ih (fun v mem => all v (.tail _ mem))⟩
    rw [agrees,read]
    exact same

end JsProof.Test262.RegExpSplitDynamic.SplitFlow
