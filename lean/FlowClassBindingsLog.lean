import FlowClassBindingsPost

/-! Concatenate the observed events while threading the actual lexical
    environment. Silent actions still execute and pass on their state. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ClassBindings.BindingFlow
open Values Objects
open Flow (Runs)
open Flow.Effect (Implements)

def rows : List Observation → Prop
  | [] => True
  | o::os => Diagonal o ∧ rows os

def log : List Post → Task (List Observation)
  | [] => .done []
  | step::rest =>
    (post step).bind fun event =>
    (log rest).bind fun tail =>
      .done (event.toList ++ tail)

variable {s t : State} {op : Post} {xs ys : List Post} {out : List Observation}

theorem rows_cons {event : Option Observation} :
    rows (event.toList ++ out) ↔ Matches event ∧ rows out := by
  cases event with
  | none => exact ⟨fun h => ⟨trivial,h⟩,fun h => h.2⟩
  | some => rfl

theorem log_cons :
    Runs machine (log (op::xs)) s out t ↔
      ∃ event u tail, Runs machine (post op) s event u ∧ Runs machine (log xs) u tail t ∧
        out = event.toList ++ tail := by
  rw [log,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,first,rest⟩
    obtain ⟨_,_,more,last⟩ := Runs.bind_iff.mp rest
    cases last
    exact ⟨_,_,_,first,more,rfl⟩
  · rintro ⟨_,_,_,first,more,rfl⟩
    exact ⟨_,_,first,Runs.bind_iff.mpr ⟨_,_,more,.done⟩⟩

theorem log_iff :
    Runs machine (log xs) s out t ∧ rows out ↔ AllObserved s xs ⟨t,out⟩ := by
  constructor
  · induction xs generalizing s out with
    | nil =>
      rintro ⟨empty,_⟩
      cases empty
      exact .done
    | cons op xs ih =>
      rintro ⟨ran,ok⟩
      obtain ⟨_,_,_,one,more,rfl⟩ := log_cons.mp ran
      obtain ⟨hit,tail⟩ := rows_cons.mp ok
      exact .next (post_iff.mp ⟨one,hit⟩) (ih ⟨more,tail⟩)
  · suffices ∀ {s xs r}, AllObserved s xs r →
        Runs machine (log xs) s r.events r.final ∧ rows r.events from this
    intro s xs result ok
    induction ok with
    | done => exact ⟨.done,trivial⟩
    | next first _ ih =>
      obtain ⟨run,hit⟩ := post_iff.mpr first
      exact ⟨log_cons.mpr ⟨_,_,_,run,ih.1,rfl⟩,rows_cons.mpr ⟨hit,ih.2⟩⟩

theorem log_split :
    Runs machine (log (xs ++ ys)) s out t ↔
      ∃ first u last, Runs machine (log xs) s first u ∧ Runs machine (log ys) u last t ∧
        out = first ++ last := by
  induction xs generalizing s out with
  | nil =>
    constructor
    · exact fun run => ⟨[],s,out,.done,run,rfl⟩
    · rintro ⟨_,_,_,start,ran,rfl⟩
      cases start
      exact ran
  | cons op xs ih =>
    rw [List.cons_append,log_cons]
    constructor
    · rintro ⟨event,u,tail,head,rest,rfl⟩
      obtain ⟨pre,v,suffix,one,two,rfl⟩ := ih.mp rest
      exact ⟨_,v,suffix,log_cons.mpr ⟨_,_,_,head,one,rfl⟩,two,(List.append_assoc ..).symm⟩
    · rintro ⟨first,mid,last,left,right,rfl⟩
      obtain ⟨event,u,rest,head,tail,rfl⟩ := log_cons.mp left
      exact ⟨event,u,_,head,ih.mpr ⟨rest,mid,last,tail,right,rfl⟩,List.append_assoc ..⟩

theorem log_append :
    Evaluates (log (xs ++ ys)) s out t ↔
      ∃ first u last, Evaluates (log xs) s first u ∧ Evaluates (log ys) u last t ∧
        out = first ++ last := by
  rw [Evaluates,Flow.VM.execution_iff,log_split]
  constructor
  · rintro ⟨_,_,_,one,two,rfl⟩
    exact ⟨_,_,_,Flow.VM.execution_iff.mpr one,Flow.VM.execution_iff.mpr two,rfl⟩
  · rintro ⟨_,_,_,one,two,rfl⟩
    exact ⟨_,_,_,Flow.VM.execution_iff.mp one,Flow.VM.execution_iff.mp two,rfl⟩

end JsProof.Test262.ClassBindings.BindingFlow
