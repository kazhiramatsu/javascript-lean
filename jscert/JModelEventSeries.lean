import FlowLinear

/-!
Execute effectful statements with ordered event lists. Splitting a run
retains the exact intermediate state as well as the partition of events.
A selected statement can then be inspected independently of its context.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.EventSeries
open Flow
variable {W Q R C E : Type} {sys : System W Q R}
  {step : C → Plan W Q R (List E)} {s t : W} {c : C}
  {cs xs ys : List C} {es : List E}

def collect (step : C → Plan W Q R (List E)) : List C → Plan W Q R (List E)
  | [] => .done []
  | c :: cs => (step c).bind fun head =>
      (collect step cs).bind fun tail => .done (head ++ tail)

theorem nil :
    Runs sys (collect step []) s es t ↔ es = [] ∧ s = t := by
  rw [collect,Runs.done_iff]
  exact and_congr Eq.comm Iff.rfl

theorem cons :
    Runs sys (collect step (c :: cs)) s es t ↔
      ∃ head mid tail, Runs sys (step c) s head mid ∧
        Runs sys (collect step cs) mid tail t ∧ es = head ++ tail := by
  rw [collect,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,first,more⟩
    obtain ⟨_,_,last,done⟩ := Runs.bind_iff.mp more
    obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp done
    exact ⟨_,_,_,first,last,rfl⟩
  · rintro ⟨_,_,_,first,last,rfl⟩
    exact ⟨_,_,first,Runs.bind_iff.mpr ⟨_,_,last,.done⟩⟩

theorem append :
    Runs sys (collect step (xs ++ ys)) s es t ↔
      ∃ left mid right, Runs sys (collect step xs) s left mid ∧
        Runs sys (collect step ys) mid right t ∧ es = left ++ right := by
  induction xs generalizing s es with
  | nil =>
    rw [List.nil_append]
    constructor
    · intro run; exact ⟨[],s,es,.done,run,rfl⟩
    · rintro ⟨_,_,_,one,two,rfl⟩
      obtain ⟨rfl,rfl⟩ := nil.mp one
      exact two
  | cons x xs ih =>
    rw [List.cons_append,cons]
    constructor
    · rintro ⟨head,mid,tail,one,more,rfl⟩
      obtain ⟨left,join,right,first,last,rfl⟩ := ih.mp more
      exact ⟨_,join,right,cons.mpr ⟨head,mid,left,one,first,rfl⟩,last,
        (List.append_assoc ..).symm⟩
    · rintro ⟨left,join,right,first,last,rfl⟩
      obtain ⟨head,mid,tail,one,more,rfl⟩ := cons.mp first
      exact ⟨head,mid,_,one,ih.mpr ⟨tail,join,right,more,last,rfl⟩,List.append_assoc ..⟩

theorem focus :
    Runs sys (collect step (xs ++ c :: ys)) s es t ↔
      ∃ left before atCommand after right, Runs sys (collect step xs) s left before ∧
        Runs sys (step c) before atCommand after ∧ Runs sys (collect step ys) after right t ∧
        es = left ++ (atCommand ++ right) := by
  rw [append]
  constructor
  · rintro ⟨_,_,_,first,last,rfl⟩
    obtain ⟨_,_,_,one,more,rfl⟩ := cons.mp last
    exact ⟨_,_,_,_,_,first,one,more,rfl⟩
  · rintro ⟨_,_,_,_,_,first,one,more,rfl⟩
    exact ⟨_,_,_,first,cons.mpr ⟨_,_,_,one,more,rfl⟩,rfl⟩

end JsProof.JSCert.Registered.EventSeries
