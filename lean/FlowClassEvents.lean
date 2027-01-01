import FlowEffect

/-!
Compile a sequence with one event per instruction. The split theorem
retains the intermediate state and the order of the observed events.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.Events

variable {W Q R C E : Type} {sys : System W Q R} {s t : W}
  {step : C → Plan W Q R E} {x : C} {xs ys : List C} {log : List E}

def compile (step : C → Plan W Q R E) : List C → Plan W Q R (List E)
  | [] => .done []
  | x :: xs => (step x).bind fun event =>
    (compile step xs).bind fun tail => .done (event :: tail)

theorem cons :
    Runs sys (compile step (x :: xs)) s log t ↔
      ∃ event mid tail, Runs sys (step x) s event mid ∧
        Runs sys (compile step xs) mid tail t ∧ log = event :: tail := by
  rw [compile,Runs.bind_iff]
  constructor
  · rintro ⟨event,mid,one,tail⟩
    obtain ⟨rest,_,more,last⟩ := Runs.bind_iff.mp tail
    cases last
    exact ⟨event,mid,rest,one,more,rfl⟩
  · rintro ⟨event,mid,tail,one,more,rfl⟩
    exact ⟨_,_,one,Runs.bind_iff.mpr ⟨_,_,more,.done⟩⟩

theorem append :
    Runs sys (compile step (xs ++ ys)) s log t ↔
      ∃ first mid last, Runs sys (compile step xs) s first mid ∧
        Runs sys (compile step ys) mid last t ∧ log = first ++ last := by
  induction xs generalizing s log with
  | nil =>
    constructor
    · exact fun run => ⟨[],s,log,.done,run,rfl⟩
    · rintro ⟨_,_,_,start,ran,rfl⟩
      cases start
      exact ran
  | cons x xs ih =>
    rw [List.cons_append,cons]
    constructor
    · rintro ⟨event,u,tail,head,rest,rfl⟩
      obtain ⟨pre,v,suffix,one,two,rfl⟩ := ih.mp rest
      exact ⟨_,v,suffix,cons.mpr ⟨_,_,_,head,one,rfl⟩,two,rfl⟩
    · rintro ⟨first,mid,last,left,right,rfl⟩
      obtain ⟨event,u,rest,head,tail,rfl⟩ := cons.mp left
      exact ⟨event,u,_,head,ih.mpr ⟨rest,mid,last,tail,right,rfl⟩,rfl⟩

theorem length (run : Runs sys (compile step xs) s log t) : log.length = xs.length := by
  induction xs generalizing s log with
  | nil => cases run; rfl
  | cons x xs ih =>
    obtain ⟨_,_,_,_,tail,rfl⟩ := cons.mp run
    exact congrArg Nat.succ (ih tail)

theorem trace_append {e : Expansion W Q R} :
    VM.Trace e (VM.start (compile step (xs ++ ys)) s) (VM.start (.done log) t) ↔
      ∃ first mid last,
        VM.Trace e (VM.start (compile step xs) s) (VM.start (.done first) mid) ∧
        VM.Trace e (VM.start (compile step ys) mid) (VM.start (.done last) t) ∧
        log = first ++ last := by
  rw [VM.execution_iff,append]
  constructor
  · rintro ⟨_,_,_,left,right,rfl⟩
    exact ⟨_,_,_,VM.execution_iff.mpr left,VM.execution_iff.mpr right,rfl⟩
  · rintro ⟨_,_,_,left,right,rfl⟩
    exact ⟨_,_,_,VM.execution_iff.mp left,VM.execution_iff.mp right,rfl⟩

end JsProof.Flow.Events
