import FlowInstanceRules

/-!
Some proxies produce a never-ending succession of nonmatching parents.
Each link below has a complete, possibly effectful GetPrototypeOf.
The stack machine really enters another request before any recurrence.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Flow.Instance
open VM (Trace Spins)
variable {A : Type} {m : Module} {s t : World} {i j p : Nat}

theorem walk_edge (link : Runs (system m) (parent i) s (.ok (.object j)) t) (ne : j ≠ p)
    (k : VM.Stack World Request Reply A Reply) :
    Trace (expand m) (.active (walk i p) s k) (.active (search j p) t k) := by
  have body : Runs (plain (expand m)) (expand m (.intercept i .prototype)) s
      (.ok (.object j)) t := (Runs.send_iff.mp link).2
  refine .next (d := .active (expand m (.intercept i .prototype)) s (.push _ k)) rfl ?_
  refine (VM.forward body _).trans (.next ?_ .refl)
  dsimp only [VM.step,Plan.bind,search]
  rw [ite_eq_right ne]

theorem spins (region : World → Nat → Prop) (start : region s i)
    (step : ∀ w a, region w a → ∃ u b, Runs (system m) (parent a) w (.ok (.object b)) u ∧
      b ≠ p ∧ region u b) (k : VM.Stack World Request Reply A Reply) :
    Spins (expand m) (.active (search i p) s k) := by
  apply VM.recurring (fun c => ∃ w a, ∃ tail : VM.Stack World Request Reply A Reply,
    region w a ∧ c = .active (search a p) w tail) ⟨s,i,k,start,rfl⟩
  rintro _ ⟨w,a,tail,inside,rfl⟩
  obtain ⟨u,b,link,ne,after⟩ := step w a inside
  exact ⟨.active (walk a p) w (.push .done tail),_,rfl,
    walk_edge link ne _,u,b,_,after,rfl⟩

theorem self_loop (again : Runs (system m) (parent i) s (.ok (.object i)) s)
    (ne : i ≠ p) :
    Spins (expand m) (VM.start (search i p) s) := by
  refine spins (fun w a => w = s ∧ a = i) ⟨rfl,rfl⟩ ?_ .empty
  rintro _ _ ⟨rfl,rfl⟩
  exact ⟨_,_,again,ne,rfl,rfl⟩

end JsProof.Flow.Instance
