import FlowClassEvents
import FlowLinear

/-!
DataView programs include declarations and detachments that are silent
in the reported trace. Keep every event, including the silent steps,
until both the statement and its continuation have reached a result.
This also provides a split law at any source statement.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DataViewFlow
open Flow Flow.Linear
variable {S A B C E : Type} {s t u : S}


abbrev Trace (plan : Code S A) (s : S) (value : A) (t : S) :=
  VM.Trace expansion (VM.start plan s) (VM.start (.done value) t)

def push : Option E → List E → List E
  | none,es => es
  | some e,es => e::es

def visible : List (Option E) → List E
  | [] => []
  | x::xs => push x (visible xs)

theorem visible_append (xs ys : List (Option E)) :
    visible (xs ++ ys) = visible xs ++ visible ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append,visible,visible,ih]
    cases x <;> rfl

variable {step : C → Code S (Option E)} {xs ys : List C} {log : List E}

def scriptPlan (step : C → Code S (Option E)) (xs : List C) : Code S (List E) :=
  (Events.compile step xs).bind fun es => .done (visible es)

theorem detailed :
    Trace (scriptPlan step xs) s log t ↔
      ∃ all, Trace (Events.compile step xs) s all t ∧ visible all = log := by
  rw [Trace,VM.execution_iff,scriptPlan,Runs.bind_iff]
  constructor
  · rintro ⟨all,u,run,done⟩
    cases done
    exact ⟨all,VM.execution_iff.mpr run,rfl⟩
  · rintro ⟨all,run,rfl⟩
    exact ⟨all,t,VM.execution_iff.mp run,.done⟩

theorem counted (ran : Trace (scriptPlan step xs) s log t) :
    ∃ all, Trace (Events.compile step xs) s all t ∧ visible all = log ∧ all.length = xs.length := by
  obtain ⟨all,exec,rfl⟩ := detailed.mp ran
  exact ⟨all,exec,rfl,Events.length (VM.execution_iff.mp exec)⟩

theorem empty :
    Trace (scriptPlan step []) s log t ↔ log = [] ∧ s = t := by
  rw [Trace,trace_iff]
  constructor
  · intro h
    change some ([],s) = some (log,t) at h
    cases h
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem next {x : C} :
    Trace (scriptPlan step (x::xs)) s log t ↔
      ∃ reply mid rest, Trace (step x) s reply mid ∧ Trace (scriptPlan step xs) mid rest t ∧
        log = push reply rest := by
  rw [detailed]
  constructor
  · rintro ⟨all,run,rfl⟩
    obtain ⟨reply,mid,tail,head,rest,rfl⟩ := Events.cons.mp (VM.execution_iff.mp run)
    exact ⟨reply,mid,visible tail,VM.execution_iff.mpr head,
      detailed.mpr ⟨tail,VM.execution_iff.mpr rest,rfl⟩,rfl⟩
  · rintro ⟨reply,mid,rest,head,tail,rfl⟩
    obtain ⟨all,run,rfl⟩ := detailed.mp tail
    exact ⟨reply::all,VM.execution_iff.mpr (Events.cons.mpr
      ⟨_,_,_,VM.execution_iff.mp head,VM.execution_iff.mp run,rfl⟩),rfl⟩

theorem split :
    Trace (scriptPlan step (xs ++ ys)) s log t ↔
      ∃ first mid last, Trace (scriptPlan step xs) s first mid ∧
        Trace (scriptPlan step ys) mid last t ∧ log = first ++ last := by
  rw [detailed]
  constructor
  · rintro ⟨all,run,rfl⟩
    obtain ⟨pre,mid,tail,one,two,rfl⟩ := Events.trace_append.mp run
    exact ⟨_,_,_,detailed.mpr ⟨pre,one,rfl⟩,detailed.mpr ⟨tail,two,rfl⟩,visible_append pre tail⟩
  · rintro ⟨first,mid,last,one,two,rfl⟩
    obtain ⟨pre,left,rfl⟩ := detailed.mp one
    obtain ⟨tail,right,rfl⟩ := detailed.mp two
    exact ⟨pre ++ tail,Events.trace_append.mpr ⟨_,_,_,left,right,rfl⟩,visible_append pre tail⟩

end JsProof.Test262.DataViewFlow
