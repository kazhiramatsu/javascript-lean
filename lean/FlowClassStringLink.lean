import FlowClassStringMethod

/-! Run a single member call. Its lookup, arguments, string plan and
    length precondition are separate actions with shared state. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringCalls.CallFlow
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
open ArgumentFlow (args_effect)
open StringSplit.SplitFlow (load)
open Flow.StringPlan (compile)

abbrev engine := StringSplit.SplitFlow.methods.strings

theorem models : Flow.StringPlan.Models engine ops := StringSplit.SplitFlow.models.methods

theorem room_iff {events} : hasRoom events = true ↔ Room events := by
  refine ⟨has_room,?_⟩
  rintro ⟨r,v,s,q,tail,rfl,safe⟩
  exact decide_eq_true (Nat.le_trans (Nat.le_add_left ..) (safe (.ofNat 0)))

theorem arguments_iff {xs h vs u} : args xs h = some (vs,u) ↔ Arguments xs h vs u := by
  refine ⟨evaluated,?_⟩
  intro ok
  induction ok with
  | nil => rfl
  | cons first _ ih =>
    dsimp only [args]
    rw [first]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [ih]
    rfl

def link (x : Link) (r : V) : Code Datum :=
  (load r x.method.key).bind fun
  | .normal fn =>
    if fn = x.method.value then
      (Flow.Events.compile input x.arguments).bind fun vs =>
      (compile engine ops (x.method.plan r vs)).bind fun out =>
      match out.result with
      | .normal d =>
        if x.method = lastMethod then insist (hasRoom out.events) (.done d)
        else .done d
      | _ => .blocked "abrupt string call"
    else .blocked "wrong string method"
  | _ => .blocked "abrupt member lookup"

theorem link_effect (x r h) : effect (link x r) h = x.run r h := by
  dsimp only [link,Link.run]
  apply receiving (fetch_effect r x.method h)
  intro fn t
  cases fn with
  | normal fn =>
    dsimp only
    by_cases ok : fn = x.method.value
    · rw [ite_eq_left ok,ite_eq_left ok]
      apply receiving (args_effect x.arguments t)
      intro vs u
      rw [sequence,Flow.StringPlan.compile_effect models]
      cases (x.method.plan r vs).run ops u with
      | none => rfl
      | some out =>
        rcases out with ⟨(d|_|_),last,es⟩ <;> try rfl
        dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,Flow.StringPlan.pair]
        by_cases check : x.method = lastMethod
        · rw [ite_eq_left check,ite_eq_left check]
          cases hasRoom es <;> rfl
        rw [ite_eq_right check,ite_eq_right check]
        rfl
    rw [ite_eq_right ok,ite_eq_right ok]
    rfl
  | _ => rfl

theorem applied_iff {x : Link} {r h d t} : x.run r h = some (d,t) ↔ Applied x r h d t := by
  refine ⟨applied,?_⟩
  rintro ⟨u,vs,v,out,read,argsHit,exec,_,result,rfl,room⟩
  dsimp only [Link.run]
  rw [lookup_iff.mpr read]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [ite_eq_left rfl,arguments_iff.mpr argsHit]
  dsimp only [Option.bind_some]
  rw [exec.run]
  dsimp only [Option.bind_some]
  rw [result]
  dsimp only
  by_cases check : x.method = lastMethod
  · rw [ite_eq_left check,ite_eq_left (room_iff.mpr (room check))]
    rfl
  rw [ite_eq_right check]
  rfl

theorem link_iff {x r h d t} : Flow.Runs machine (link x r) h d t ↔ Applied x r h d t := by
  rw [Flow.Linear.runs_iff,link_effect,applied_iff]

end JsProof.Test262.StringCalls.CallFlow
