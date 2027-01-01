import FlowAsyncElementsCheck

/-! Explicit per-assertion execution, preserving both the event list
    and the complete heap at any split in the callback. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncElementsComposition
open Values Objects Classes Classes.ClassFlow
open Flow (Runs)

variable {h t u : Store}

variable {A : Type} {single : A → ProgramStep Fields.Event}
  {x : A} {xs ys : List A} {events : List Fields.Event}

def collect (single : A → ProgramStep Fields.Event) : List A → ProgramStep (List Fields.Event)
  | [] => .done []
  | x :: xs =>
    (single x).bind fun evt =>
      (collect single xs).bind fun rest => .done (evt :: rest)

theorem collect_cons :
    Runs machine (collect single (x :: xs)) h events t ↔
      ∃ evt mid rest, Runs machine (single x) h evt mid ∧
        Runs machine (collect single xs) mid rest t ∧ events = evt :: rest := by
  rw [collect,Runs.bind_iff]
  constructor
  · rintro ⟨evt,mid,one,tail⟩
    obtain ⟨rest,_,more,last⟩ := Runs.bind_iff.mp tail
    cases last
    exact ⟨evt,mid,rest,one,more,rfl⟩
  · rintro ⟨evt,mid,rest,one,more,rfl⟩
    exact ⟨evt,mid,one,Runs.bind_iff.mpr ⟨_,_,more,.done⟩⟩

theorem collect_append :
    Runs machine (collect single (xs ++ ys)) h events t ↔ ∃ first mid last,
      Runs machine (collect single xs) h first mid ∧
      Runs machine (collect single ys) mid last t ∧ events = first ++ last := by
  induction xs generalizing h events with
  | nil =>
    constructor
    · exact fun run => ⟨[],h,events,.done,run,rfl⟩
    · rintro ⟨_,_,_,start,ran,rfl⟩
      cases start
      exact ran
  | cons x xs ih =>
    rw [List.cons_append,collect_cons]
    constructor
    · rintro ⟨evt,u,tail,head,rest,rfl⟩
      obtain ⟨pre,v,suffix,one,two,rfl⟩ := ih.mp rest
      exact ⟨_,v,suffix,collect_cons.mpr ⟨_,_,_,head,one,rfl⟩,two,rfl⟩
    · rintro ⟨first,mid,last,left,right,rfl⟩
      obtain ⟨evt,u,rest,head,tail,rfl⟩ := collect_cons.mp left
      exact ⟨evt,u,_,head,ih.mpr ⟨rest,mid,last,tail,right,rfl⟩,rfl⟩

theorem collect_iff {env : Fields.Env} {cs : List Fields.Check} :
    Runs machine (collect (observe false env) cs) h events t ↔
      Fields.Completes env h cs events t := by
  induction cs generalizing h events with
  | nil =>
    constructor
    · intro run; cases run; exact .done
    · intro ok; cases ok; exact .done
  | cons c cs ih =>
    rw [collect_cons]
    constructor
    · rintro ⟨_,_,_,head,tail,rfl⟩
      exact .next (observe_iff.mp head) (ih.mp tail)
    · intro ok
      cases ok with
      | next head tail => exact ⟨_,_,_,observe_iff.mpr head,ih.mpr tail,rfl⟩

theorem collect_exact (env : Fields.Env) (cs : List Fields.Check) :
    At (collect (observe true env) cs) h (Fields.execute env h cs) := by
  induction cs generalizing h with
  | nil => exact At.done
  | cons c cs ih =>
    rw [collect,Fields.execute]
    apply At.chain (observe_exact env c)
    intro evt mid
    apply At.chain (ih (h:=mid))
    intro rest last
    exact At.done

theorem fields_callback (env : Fields.Env) (cs : List Fields.Check) :
    Updates ((collect (observe true env) cs).bind fun _ => .done ()) h
      (AsyncElements.checkFields env cs h) :=
  At.forget (collect_exact env cs)

end JsProof.Test262.AsyncElementsComposition
