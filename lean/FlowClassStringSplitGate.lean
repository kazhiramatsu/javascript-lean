import FlowClassStringSplitBorrow

/-! The primitive route accepts only absence of @@split. The RegExp
    route allocates its receiver and checks the selected native function.
    It must receive the actual subject and limit in that order. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringSplit.SplitFlow
open Objects
open Flow.Linear (effect sequence fetch insist machine emit expectTrue Confirms)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open Values (Text Datum Number)
open PrimitiveHome (key)
open StringScripts (World State getter)
open StringScripts.StringFlow (Code V OutcomeCode get get_effect fire fires allocate)
open Flow.Linear (effect_of_implements)
open StringCalls.ArgumentFlow (input input_effect asText asText_effect)
open Flow.StringProtocol (getV_iff)

def route (r : V) (d : Datum) : Separator → Code Unit
  | .plain v =>
    (Flow.StringProtocol.run .es2025 methods dispatch (request r (.primitive v) d)).bind fun
    | .normal none => .done ()
    | _ => .blocked "expected intrinsic fallback"
  | .regexp _ =>
    (allocate regexp).bind fun i =>
      (Flow.StringProtocol.getV methods dispatch (request r (.object i) d)).bind fun
      | .normal f => expectTrue (decide (f = regexpFn))
      | _ => .blocked "failed RegExp protocol lookup"

def setup (r : V) (sep : Separator) (d : Datum) : Code Unit :=
  if Strings.nullish r then .blocked "missing split receiver" else route r d sep

theorem setup_effect (r sep d h) :
    effect (setup r sep d) h = (gate h r sep d).map receipt := by
  rw [setup,gate.eq_def]
  cases Strings.nullish r
  · rw [ite_eq_right (by decide),ite_eq_right (by decide)]
    cases sep with
    | plain v =>
      rw [route]
      apply Flow.Linear.Gate.value (effect_of_implements
        (Flow.StringProtocol.run_iff models .es2025 (request r (.primitive v) d)) h)
      intro result t
      rcases result with (_|_)|_|_ <;> rfl
    | regexp p =>
      rw [route,sequence]
      let i := (h.allocate regexp).1
      let t := (h.allocate regexp).2
      change effect ((Flow.StringProtocol.getV methods dispatch (request r (.object i) d)).bind
        fun out => match out with
        | .normal f => expectTrue (decide (f = regexpFn))
        | _ => .blocked "failed RegExp protocol lookup") t = _
      dsimp only
      apply Flow.Linear.Gate.value (effect_of_implements (getV_iff models (request r (.object i) d)) t)
      intro value u
      cases value with
      | normal f =>
        dsimp only
        by_cases ok : f = regexpFn
        · rw [decide_eq_true ok,ite_eq_left ok];rfl
        · rw [decide_eq_false ok,ite_eq_right ok];rfl
      | _ => rfl
  · rfl

theorem gate_iff {r sep d h t} : gate h r sep d = some t ↔ Gate h r d sep t := by
  refine ⟨gated,?_⟩
  intro ok
  cases ok with
  | plain valid exec =>
    rw [gate,valid,ite_eq_right (by decide)]
    rw [Strings.Protocol.run_iff.mpr exec]
    rfl
  | @regexpCall i t _ pattern valid alloc got _ =>
    rw [gate,valid,ite_eq_right (by decide)]
    rw [alloc]
    have selected : Strings.Protocol.getV dispatch t (request r (.object i) d) =
        some (.normal regexpFn,_) := Objects.get_iff.mp got
    dsimp only
    rw [selected]
    rfl

end JsProof.Test262.StringSplit.SplitFlow
