import JModelAtomicLockQuery

/-!
Execute assignments, discards and comparisons against one position
counter and slot file. Comparison operands run from left to right.
The log order follows source order, including repeated queries.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AtomicLockScript
open Test262 Test262.AtomicLockFree
open Flow.Linear (Code machine)
open AtomicLockQuery (ask ask_iff read_iff)
variable {stable : Bool} {s t : AtomicLockFree.State}
    {log : List Comparison} {code : List AtomicLockFree.Command}

def scriptPlan (stable : Bool) : List AtomicLockFree.Command →
    Code AtomicLockFree.State (List Comparison)
  | [] => .done []
  | .assign slot x::xs =>
      (ask stable x).bind fun answer =>
        .read fun s => .write (s.set slot (some answer)) (scriptPlan stable xs)
  | .discard slot::xs => .read fun s => .write (s.set slot none) (scriptPlan stable xs)
  | .compare l r message::xs =>
      (AtomicLockQuery.read stable l).bind fun a =>
        (AtomicLockQuery.read stable r).bind fun b =>
          (scriptPlan stable xs).bind fun tail => .done (⟨a,b,message⟩::tail)

theorem script_iff : Flow.Runs machine (scriptPlan stable code) s log t ↔
    Executed stable s code log t := by
  induction code generalizing s log with
  | nil =>
    rw [scriptPlan,Flow.Runs.done_iff]
    exact ⟨fun ⟨a,b⟩ => by cases a; cases b; exact .nil,
      fun h => by cases h; exact ⟨rfl,rfl⟩⟩
  | cons op xs ih =>
    cases op with
    | assign slot x =>
      rw [scriptPlan,Flow.Runs.bind_iff]
      constructor
      · rintro ⟨answer,mid,hit,rest⟩
        exact .assign (ask_iff.mp hit)
          (ih.mp (Flow.Runs.write_iff.mp (Flow.Runs.read_iff.mp rest)))
      · intro h
        cases h with
        | assign hit rest => exact ⟨_,_,ask_iff.mpr hit,.read (.write (ih.mpr rest))⟩
    | discard slot =>
      rw [scriptPlan,Flow.Runs.read_iff,Flow.Runs.write_iff,ih]
      exact ⟨Executed.discard,fun h => by cases h with | discard rest => exact rest⟩
    | compare l r message =>
      rw [scriptPlan,Flow.Runs.bind_iff]
      constructor
      · rintro ⟨a,u,left,rest⟩
        obtain ⟨b,v,right,last⟩ := Flow.Runs.bind_iff.mp rest
        obtain ⟨tail,w,more,done⟩ := Flow.Runs.bind_iff.mp last
        obtain ⟨rfl,rfl⟩ := Flow.Runs.done_iff.mp done
        exact .compare (read_iff.mp left) (read_iff.mp right) (ih.mp more)
      · intro h
        cases h with
        | compare left right tail =>
          exact ⟨_,_,read_iff.mpr left,Flow.Runs.bind_iff.mpr ⟨_,_,read_iff.mpr right,
            Flow.Runs.bind_iff.mpr ⟨_,_,ih.mpr tail,.done⟩⟩⟩

theorem fixed_width (label : Values.Text) :
    ∃ t, Flow.Runs machine (scriptPlan true (bigCode label)) {} [bigProbe label,bigProbe label] t ∧
      t.position = 4 ∧ t.slots .observed = none := by
  obtain ⟨t,ran,pos,empty⟩ := widths label
  exact ⟨t,script_iff.mpr ran,pos,empty⟩

theorem varying_width (label : Values.Text) :
    ∃ log t a c, Flow.Runs machine (scriptPlan false (bigCode label)) {} log t ∧
      c ∈ log ∧ ¬ c.holds a := by
  obtain ⟨l,t,a,c,ran,mem,bad⟩ := need_stability label
  exact ⟨l,t,a,c,script_iff.mpr ran,mem,bad⟩

end JsProof.JSCert.Registered.AtomicLockScript
