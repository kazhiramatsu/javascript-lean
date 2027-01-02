import JModelYieldCommands

/-!
Every command leaves its own ordered response log. Splitting the code at any list boundary recovers the intermediate memory and the exact prefix and suffix logs.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.Delegation
open Test262
open YieldDelegate (Query Response Event Phase Host Receipt)
open Flow (Runs Visits)

open YieldDelegate (Memory Instruction Entry Observation Driver Command Step V Ran)

def series : List Command → VM (List Entry)
  | [] => .done []
  | c :: cs => (instruction c.instruction).bind fun xs =>
    (series cs).bind fun ys => .done (xs ++ ys)

variable {s u : Memory} {xs : List Entry} {cs ds : List Command} {c : Command}

theorem cons : Runs sys (series (c :: cs)) s xs u ↔
    ∃ a t b, Step s c.instruction (a,t) ∧ Runs sys (series cs) t b u ∧ a ++ b = xs := by
  rw [series,Runs.bind_iff]
  constructor
  · rintro ⟨a,t,head,tail⟩
    obtain ⟨b,_,more,finish⟩ := Runs.bind_iff.mp tail
    cases finish
    exact ⟨a,t,b,action_iff.mp head,more,rfl⟩
  · rintro ⟨a,t,b,head,more,rfl⟩
    exact ⟨a,t,action_iff.mpr head,Runs.bind_iff.mpr ⟨b,u,more,.done⟩⟩

theorem run_iff : Runs sys (series cs) s xs u ↔ Ran s cs (xs,u) := by
  constructor
  · intro h
    induction cs generalizing s xs with
    | nil => rw [series] at h; cases h; exact .nil
    | cons _ _ ih =>
      obtain ⟨a,t,b,first,more,rfl⟩ := cons.mp h
      exact .cons first (ih more)
  · intro h
    induction cs generalizing s xs with
    | nil => cases h; exact .done
    | cons _ _ ih =>
      cases h with
      | cons first more => exact cons.mpr ⟨_,_,_,first,ih more,rfl⟩

theorem append : Runs sys (series (cs ++ ds)) s xs u ↔
    ∃ a t b, Runs sys (series cs) s a t ∧ Runs sys (series ds) t b u ∧ a ++ b = xs := by
  induction cs generalizing s xs with
  | nil =>
    constructor
    · intro h
      exact ⟨[],s,xs,.done,h,rfl⟩
    · rintro ⟨_,_,_,first,more,rfl⟩
      rw [series] at first; cases first; exact more
  | cons c cs ih =>
    rw [List.cons_append,cons]
    constructor
    · rintro ⟨_,_,_,step,rest,rfl⟩
      obtain ⟨a,t,b,first,more,rfl⟩ := ih.mp rest
      exact ⟨_,t,b,cons.mpr ⟨_,_,a,step,first,rfl⟩,more,List.append_assoc ..⟩
    · rintro ⟨_,t,b,first,more,rfl⟩
      obtain ⟨_,_,a,step,rest,rfl⟩ := cons.mp first
      exact ⟨_,_,_,step,ih.mpr ⟨a,t,b,rest,more,rfl⟩,(List.append_assoc ..).symm⟩

end JsProof.JSCert.Registered.Delegation
