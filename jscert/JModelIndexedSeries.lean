import FlowMachine

/-!
Thread a stream of external observations through statements. Splitting
the list at any position gives the exact stream index and the actual
intermediate state. The result holds with request policies and after
they have been erased.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.IndexedSeries
open Flow
variable {W Q R C : Type} {sys : System W Q R} {s t : W} {k : Nat}
  {step : Nat → C → Plan W Q R Unit} {x : C} {xs ys : List C}

def compile (step : Nat → C → Plan W Q R Unit) : Nat → List C → Plan W Q R Unit
  | _,[] => .done ()
  | k,q::qs => (step k q).bind fun _ => compile step (k+1) qs

theorem nil : Runs sys (compile step k []) s () t ↔ s = t := by
  rw [compile,Runs.done_iff,and_iff_right rfl]

theorem cons :
    Runs sys (compile step k (x::xs)) s () t ↔
      ∃ u, Runs sys (step k x) s () u ∧ Runs sys (compile step (k+1) xs) u () t := by
  rw [compile,Runs.bind_iff]
  exact ⟨fun ⟨⟨⟩,u,first,rest⟩ => ⟨u,first,rest⟩,fun ⟨u,first,rest⟩ => ⟨(),u,first,rest⟩⟩

theorem append :
    Runs sys (compile step k (xs ++ ys)) s () t ↔
    ∃ u, Runs sys (compile step k xs) s () u ∧
      Runs sys (compile step (k+xs.length) ys) u () t := by
  induction xs generalizing k s with
  | nil =>
    rw [List.nil_append,List.length_nil,Nat.add_zero]
    constructor
    · exact fun run => ⟨s,nil.mpr rfl,run⟩
    · rintro ⟨_,head,run⟩
      cases nil.mp head
      exact run
  | cons x xs ih =>
    rw [List.cons_append,cons,List.length_cons,Nat.add_succ k xs.length,← Nat.succ_add k xs.length]
    constructor
    · rintro ⟨a,one,more⟩
      obtain ⟨b,pre,later⟩ := ih.mp more
      exact ⟨b,cons.mpr ⟨a,one,pre⟩,later⟩
    · rintro ⟨b,pre,later⟩
      obtain ⟨a,one,more⟩ := cons.mp pre
      exact ⟨a,one,ih.mpr ⟨b,more,later⟩⟩

theorem focus :
    Runs sys (compile step k (xs ++ x::ys)) s () t ↔
    ∃ a b, Runs sys (compile step k xs) s () a ∧ Runs sys (step (k+xs.length) x) a () b ∧
      Runs sys (compile step (k+xs.length+1) ys) b () t := by
  rw [append]
  constructor
  · rintro ⟨a,first,more⟩
    obtain ⟨b,one,later⟩ := cons.mp more
    exact ⟨a,b,first,one,later⟩
  · rintro ⟨a,b,first,one,later⟩
    exact ⟨a,first,cons.mpr ⟨b,one,later⟩⟩

theorem trace {exp : Expansion W Q R} :
    VM.Trace exp (VM.start (compile step k (xs ++ ys)) s) (VM.start (.done ()) t) ↔
    ∃ u, VM.Trace exp (VM.start (compile step k xs) s) (VM.start (.done ()) u) ∧
      VM.Trace exp (VM.start (compile step (k+xs.length) ys) u) (VM.start (.done ()) t) := by
  rw [VM.execution_iff,append]
  exact exists_congr fun _ => and_congr VM.execution_iff.symm VM.execution_iff.symm

end JsProof.JSCert.Registered.IndexedSeries
