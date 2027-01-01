import FlowClassHomeBuild
import FlowClassHomeProbe
import FlowRun
import Test262ComputedHome

/-! Rebind the prototype between initialization and the first probe.
    Each individual probe must add exactly one event on the same home. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ComputedHome.HomeFlow
open Values (Text Number Datum)
open Objects (ObjectId Key Object)
open Flow (Runs)
open Flow.Linear (machine expansion effect runs_iff effect_of_implements)
open Flow.Effect (Implements)
open ComputedAccess (fold Steps)

variable {h t : Store}
open Flow.OrdinaryAccess (require required)
open ComputedOrder.OrderFlow (unpack repack)

variable {p : Program} {home proto : ObjectId}

def rebind (home proto : ObjectId) : Command Unit :=
  (.action (fun h => Objects.Prototypes.set h home (some proto)) "prototype mutation" :
    Command (Objects.Completion Bool)).bind fun
      | .normal true => .done ()
      | _ => .blocked "prototype change failed"

theorem rebind_iff :
    Runs machine (rebind home proto) h () t ↔ bindPrototype h home proto = some t := by
  rw [runs_iff,rebind,Flow.Linear.sequence,Flow.Linear.action,bindPrototype]
  cases Objects.Prototypes.set h home (some proto) with
  | none => exact ⟨fun bad => (by cases bad),fun bad => by cases bad⟩
  | some pair =>
    rcases pair with ⟨⟨_|_⟩|_|_,u⟩ <;> constructor <;> intro eq <;> cases eq <;> rfl

theorem active (run : Runs machine (rebind home proto) h () t) :
    ∃ o, t.node home = some o ∧ o.prototype = some proto :=
  active_parent (rebind_iff.mp run)

def inspect (home : ObjectId) (p : Probe) : Command Unit :=
  .read fun before =>
  (probe home p).bind fun result =>
  .read fun after =>
    require (result = p.expected)
      (require (after.extra.valid = true)
        (require (oneCall home before after = true) (.done ())))

theorem inspect_iff {probeItem} : Runs machine (inspect home probeItem) h () t ↔
    perform home h probeItem = some t := by
  rw [inspect,Runs.read_iff,Runs.bind_iff,perform]
  constructor
  · rintro ⟨_,_,ran,last⟩
    rw [runs_iff,probe_effect] at ran
    rw [Runs.read_iff,required,required,required] at last
    obtain ⟨value,valid,calls,done⟩ := last
    cases done
    refine repack ran ?_
    dsimp only
    rw [ite_eq_left ⟨value,valid,calls⟩]
  · intro eq
    obtain ⟨⟨v,u⟩,ran,last⟩ := unpack eq
    dsimp only at last
    by_cases ok : v = probeItem.expected ∧ u.extra.valid = true ∧ oneCall home h u = true
    · rw [ite_eq_left ok] at last
      cases last
      exact ⟨_,_,runs_iff.mpr ((probe_effect ..).trans ran),.read (required.mpr
        ⟨ok.1,required.mpr ⟨ok.2.1,required.mpr ⟨ok.2.2,.done ..⟩⟩⟩)⟩
    · rw [ite_eq_right ok] at last
      cases last

def tests (home : ObjectId) := Flow.Series.compile (inspect home)

theorem tests_iff {xs} :
    Runs machine (tests home xs) h () t ↔ Steps (Observed home) h xs t :=
  (series_iff inspect_iff).trans (ComputedAccess.fold_iff perform_iff)

def Eval (c : Command Unit) (s u : Store) :=
  Flow.VM.Trace expansion (Flow.VM.start c s) (Flow.VM.start (.done ()) u)

theorem append_tests {xs ys} : Eval (tests home (xs ++ ys)) h t ↔
    ∃ u, Eval (tests home xs) h u ∧ Eval (tests home ys) u t :=
  Flow.Series.trace_append

def compile (p : Program) : Command Unit :=
  (create p).bind fun pair =>
    (rebind pair.1 pair.2).bind fun _ => tests pair.1 p.probes

def Execution (p : Program) (t : Store) := Eval (compile p) initial t

theorem execution_iff : Execution p t ↔
    ∃ home proto base ready, objects p = some (home,proto,base) ∧
      bindPrototype base home proto = some ready ∧ Steps (Observed home) ready p.probes t := by
  rw [Execution,Eval,Flow.VM.execution_iff,compile,Runs.bind_iff]
  constructor
  · rintro ⟨⟨_,_⟩,_,made,more⟩
    obtain ⟨⟨⟩,_,modified,seen⟩ := Runs.bind_iff.mp more
    exact ⟨_,_,_,_,create_iff.mp made,rebind_iff.mp modified,tests_iff.mp seen⟩
  · rintro ⟨home,proto,_,_,made,modified,seen⟩
    exact ⟨(home,proto),_,create_iff.mpr made,Runs.bind_iff.mpr
      ⟨(),_,rebind_iff.mpr modified,tests_iff.mpr seen⟩⟩

theorem unique (left : Execution p h) (right : Execution p t) : h = t :=
  ((Flow.VM.execution_iff.mp left).deterministic (Flow.VM.execution_iff.mp right)).2

theorem effects_iff : (∃ t, Execution p t) ↔ Effects p := by
  constructor
  · rintro ⟨t,ran⟩
    obtain ⟨_,_,_,_,made,modified,seen⟩ := execution_iff.mp ran
    exact ⟨_,_,_,_,t,made,modified,seen⟩
  · rintro ⟨_,_,_,_,t,made,modified,seen⟩
    exact ⟨t,execution_iff.mpr ⟨_,_,_,_,made,modified,seen⟩⟩

def Pass (caller : Bool) (src : String) :=
  ∃ ts p, LexedWith lex caller src ts ∧ parse ts = some p ∧ ∃ t, Execution p t

theorem pass_iff {caller src} : Pass caller src ↔ ComputedHome.Pass caller src := by
  constructor
  · rintro ⟨_,_,lexed,parsed,ran⟩
    exact ⟨_,_,lexed,parsed,effects_iff.mp ran⟩
  · rintro ⟨_,_,lexed,parsed,effects⟩
    exact ⟨_,_,lexed,parsed,effects_iff.mpr effects⟩

end JsProof.Test262.ComputedHome.HomeFlow
