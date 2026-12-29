import Test262DateJSONBoxState
import Test262Assert

/-!
A single growing heap supports mutations of the Script global, the
Number prototype and the Symbol prototype. For nonfinite answers the
poisoned ISO accessor or method must not have executed.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.DateJSONBox
open Objects Objects.Dates DateJSONCall
open GeneratorMeta (V)
open Values (Datum)

inductive Expect where
  | caught
  | normal (result : Datum)
  deriving Lean.ToExpr

inductive Line where
  | update (site : Site) (result : Datum)
  | probe (input : Input) (expected : Expect)
  deriving Lean.ToExpr

structure Program where
  lines : List Line
  deriving Lean.ToExpr

def history (h : H) (r : Input) (t : H) : Bool :=
  let i := h.nodes.length
  match r with
  | .accessor _ => decide (t.extra.events =
      h.extra.events ++ [⟨i+2,.object i,[]⟩])
  | .numberObject _ | .nil _ => decide (t.extra.events = h.extra.events)
  | .finite _ | .token =>
    match t.extra.events.reverse with
    | e::tail => decide (e.receiver = .object i ∧ e.args = [] ∧ tail = h.extra.events.reverse)
    | [] => false

def finish (h : H) : Expect → Objects.Completion V → Option H
  | .caught,c => observe false c h
  | .normal y,.normal (.primitive x) => if x = y then some h else none
  | _,_ => none

inductive Passed (h : H) : Expect → Objects.Completion V → H → Prop where
  | caught : Caught false c h u → Passed h .caught c u
  | normal : Harness.same x y = true → Passed h (.normal y) (.normal (.primitive x)) h

theorem passed {h e c u} (ok : finish h e c = some u) : Passed h e c u := by
  cases e with
  | caught => exact .caught (DateJSONCall.caught ok)
  | normal y =>
    cases c with
    | normal v =>
      cases v with
      | primitive x =>
        rw [finish] at ok
        split at ok
        · cases ok; exact .normal ((Harness.same_iff _ _).mpr (by assumption))
        · cases ok
      | _ => cases ok
    | _ => cases ok

def step (h : H) : Line → Option H
  | .update site d => do
    guard (site.present h)
    install h site.id (.yields (.primitive d))
  | .probe r e => do
    guard (available h)
    let (v,t) ← evaluate h r
    guard (available t)
    let (c,u) ← ToJSON.run hooks t v
    guard (history h r u)
    finish u e c

inductive Step (h : H) : Line → H → Prop where
  | update {site : Site} : site.Resolves h → Installed h site.id (.yields (.primitive d)) t →
      Step h (.update site d) t
  | probe : DateJSONRealm.Invocable h → Evaluated h r v t → DateJSONRealm.Invocable t →
      ToJSON.Steps hooks t v (c,u) → history h r u = true → Passed u e c after →
      Step h (.probe r e) after

theorem stepped {h l t} (ok : step h l = some t) : Step h l t := by
  cases l with
  | update =>
    rw [step] at ok
    obtain ⟨seen,placed⟩ := DescriptorScripts.guard_then.mp ok
    exact .update (Site.resolved seen) (installed placed)
  | probe =>
    rw [step] at ok
    obtain ⟨live,rest⟩ := DescriptorScripts.guard_then.mp ok
    obtain ⟨⟨_,_⟩,ev,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨still,rest⟩ := DescriptorScripts.guard_then.mp rest
    obtain ⟨⟨_,_⟩,ran,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨trace,done⟩ := DescriptorScripts.guard_then.mp rest
    exact .probe (ready live).2 (evaluated ev) (ready still).2 (ToJSON.run_iff.mp ran) trace (passed done)

def run (h : H) : List Line → Option H
  | [] => some h
  | l::ls => (step h l).bind fun t => run t ls

inductive Steps : H → List Line → H → Prop where
  | nil : Steps h [] h
  | more : Step h l t → Steps t ls u → Steps h (l::ls) u

theorem executed {h rows t} (ok : run h rows = some t) : Steps h rows t := by
  induction rows generalizing h with
  | nil => cases ok; exact .nil
  | cons l ls ih =>
    rw [run] at ok
    obtain ⟨_,hit,tail⟩ := Assign.bind_some_iff.mp ok
    exact .more (stepped hit) (ih tail)

def check (p : Program) := (run initial p.lines).isSome

def Verified (p : Program) :=
  DateJSONRealm.Method.json.reads initial ∧ ∃ t, Steps initial p.lines t

theorem verified {p} (ok : check p = true) : Verified p := by
  refine ⟨(ready (h := initial) rfl).1,?_⟩
  unfold check at ok
  cases hit : run initial p.lines with
  | none => rw [hit] at ok; cases ok
  | some t => exact ⟨_,executed hit⟩

end JsProof.Test262.DateJSONBox
