import FlowClassStringOrderMethods

/-! Resolve split, then run the edition-specific dispatch protocol.
    Only fallback reaches receiver, limit and separator conversion. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringSplitOrder.OrderFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open StringScripts (World State proto)
open StringScripts.StringFlow (V Code OutcomeCode allocate)
open PrimitiveHome (key)
open Values (Text Datum)

open StringSplit (splitKey splitFn)
open StringSplit.SplitFlow (load_effect lookup_iff)

def lookup (v : V) : Code Unit :=
  (StringSplit.SplitFlow.load v splitKey).bind fun x =>
    expectTrue (decide (x = .normal splitFn))

theorem lookup_iff' {v h t} :
    Runs machine (lookup v) h () t ↔ StringSplit.Lookup h splitKey splitFn v t := by
  rw [lookup,Flow.Linear.joined,load_effect]
  constructor
  · rintro ⟨_,_,got,last⟩
    obtain ⟨eq,rfl⟩ := (Confirms.test _ _).run.mp last
    cases of_decide_eq_true eq
    exact lookup_iff.mp got
  exact fun seen => ⟨_,_,lookup_iff.mpr seen,
    (Confirms.test _ _).run.mpr ⟨decide_eq_true rfl,rfl⟩⟩

def gate (ms : Methods) (r sep lim : V) : Code Unit :=
  (Flow.StringProtocol.run .es2025 (table ms) (protocol ms) ⟨.split,r,sep,lim⟩).bind fun x =>
    expectTrue (decide (x = .normal none))

theorem gate_iff {ms r sep lim h t} :
    Runs machine (gate ms r sep lim) h () t ↔
      Strings.Protocol.Executed .es2025 (protocol ms) ⟨.split,r,sep,lim⟩ h (.normal none,t) := by
  rw [gate,Runs.bind_iff]
  constructor
  · rintro ⟨x,u,ran,last⟩
    obtain ⟨eq,rfl⟩ := (Confirms.test _ _).run.mp last
    cases of_decide_eq_true eq
    exact (Flow.StringProtocol.executed (table_models ms)).mp ran
  exact fun seen => ⟨_,_,(Flow.StringProtocol.executed (table_models ms)).mpr seen,
    (Confirms.test _ _).run.mpr ⟨decide_eq_true rfl,rfl⟩⟩

def fallback (ms : Methods) (r sep lim : V) : Code (Log × Result) :=
  (Flow.StringPlan.compile (strings ms) (ops ms) (Strings.SplitOrder.plan r sep lim)).bind
    fun log => fetch (Strings.SplitOrder.output uint sep log) fun result => .done (log,result)

theorem fallback_iff {ms r sep lim h log result t} :
    Runs machine (fallback ms r sep lim) h (log,result) t ↔
      Strings.SplitOrder.Executed uint (ops ms) h r sep lim log result ∧ log.heap = t := by
  rw [fallback,Runs.bind_iff]
  constructor
  · rintro ⟨trace,u,first,last⟩
    obtain ⟨steps,rfl⟩ := (Flow.StringPlan.run_iff (string_models ms)).mp first
    cases seen : Strings.SplitOrder.output uint sep trace with
    | none => rw [seen] at last; cases last
    | some x =>
      rw [seen] at last
      cases last
      exact ⟨⟨steps,Strings.effects steps,(Strings.SplitOrder.output_iff steps).mp seen⟩,rfl⟩
  rintro ⟨⟨steps,_,endState⟩,rfl⟩
  refine ⟨log,_,(Flow.StringPlan.run_iff (string_models ms)).mpr ⟨steps,rfl⟩,?_⟩
  rw [(Strings.SplitOrder.output_iff steps).mpr endState]
  exact .done

end JsProof.Test262.StringSplitOrder.OrderFlow
