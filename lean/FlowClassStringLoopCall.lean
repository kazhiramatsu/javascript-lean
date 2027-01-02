import FlowClassStringLink

/-! Methods in a loop are read afresh before their arguments.
    The string plan consumes the receiver and arguments in order
    and retains its full list of conversion events. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringCalls.LoopFlow
open Objects
open Values (Datum Text Number)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open StringScripts (World State)
open StringScripts.StringFlow (Code V get get_effect)
open StringCalls.CallFlow (fetch_effect engine models)
open StringSplit.SplitFlow (load)
open Flow.StringPlan (compile)

variable {h t : World} {m : Method} {v : V} {vs : List V} {d : Datum}

theorem fixed {A : Type} {x : Code A} {a b z}
    (one : Flow.Runs machine x h a t) (two : Flow.Runs machine x h b z) :
    a = b ∧ t = z :=
  Prod.mk.inj (Option.some.inj
    ((Flow.Linear.runs_iff.mp one).symm.trans (Flow.Linear.runs_iff.mp two)))

def obtainMethod (m : Method) (v : V) : Code Unit :=
  (load v m.key).bind fun out => expectTrue (decide (out = .normal m.value))

theorem obtained : Flow.Runs machine (obtainMethod m v) h () t ↔ Lookup h m v t := by
  rw [obtainMethod,Flow.Linear.joined,← CallFlow.lookup_iff]
  constructor
  · rintro ⟨_,_,read,rest⟩
    obtain ⟨ok,rfl⟩ := (Confirms.test ..).run.mp rest
    rw [fetch_effect,of_decide_eq_true ok] at read
    exact read
  intro hit
  exact ⟨_,_,(fetch_effect ..).trans hit,(Confirms.test ..).run.mpr ⟨decide_eq_true rfl,rfl⟩⟩

def applyMethod (m : Method) (v : V) (vs : List V) : Code Datum :=
  (compile engine ops (m.plan v vs)).bind fun out =>
    match out.result with
    | .normal d => .done d
    | _ => .blocked "unexpected abrupt string call"

theorem applied {events} (called : Strings.Executes ops h (m.plan v vs) ⟨.normal d,t,events⟩) :
    Flow.Runs machine (applyMethod m v vs) h d t :=
  .bind ((Flow.StringPlan.run_iff models).mpr ⟨called,rfl⟩) .done

def invoke (m : Method) (v : V) (args : Code (List V)) : Code Datum :=
  (obtainMethod m v).bind fun _ =>
  args.bind (applyMethod m v)

theorem invoked {events args u w}
    (found : Lookup h m v u) (arguments : Flow.Runs machine args u vs w)
    (ran : Strings.Executes ops w (m.plan v vs) ⟨.normal d,t,events⟩) :
    Flow.Runs machine (invoke m v args) h d t :=
  .bind (obtained.mpr found) (.bind arguments (applied ran))

end JsProof.Test262.StringCalls.LoopFlow
