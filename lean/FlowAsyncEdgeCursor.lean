import FlowAsyncEdgePrefix

/-!
A direct observation after exactly n jobs. An empty queue before
the requested cut gives no state. This does not run the terminal
acceptance check and works for clients that later fail.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncEdgeComposition
open AsyncEdge (Driver Transition World)
open Flow.Linear (Code machine effect fetch)
open Flow (Runs)

variable {K D : Type}

variable {d : Driver K D} {s t : World K D} {n : Nat}

def snapshot (d : Driver K D) : Nat → Option (World K D)
  | 0 => d.launch
  | k+1 => snapshot d k >>= d.engine.step

theorem Implementation.cursor (m : Implementation d) (n : Nat) (s : World K D) :
    m.Prefix n s ↔ snapshot d n = some s := by
  induction n generalizing s with
  | zero =>
    rw [m.prefix_iff,snapshot]
    constructor
    · rintro ⟨u,launch,zero⟩
      cases LinearJobs.prefix_zero.mp zero
      exact launch
    · exact fun h => ⟨s,h,LinearJobs.prefix_zero.mpr rfl⟩
  | succ k ih =>
    rw [m.prefix_iff,snapshot]
    constructor
    · rintro ⟨u,launch,h⟩
      obtain ⟨v,front,back⟩ := (LinearJobs.prefix_add (n := k) (k := 1)).mp h
      obtain ⟨z,step,done⟩ := LinearJobs.prefix_succ.mp back
      cases LinearJobs.prefix_zero.mp done
      rw [(ih v).mp (m.prefix_iff.mpr ⟨u,launch,front⟩)]
      exact step
    · intro h
      obtain ⟨v,front,step⟩ := AsyncEdge.bind_some h
      obtain ⟨u,launch,first⟩ := m.prefix_iff.mp ((ih v).mpr front)
      exact ⟨u,launch,LinearJobs.prefix_add.mpr
        ⟨v,first,LinearJobs.prefix_succ.mpr ⟨s,step,LinearJobs.prefix_zero.mpr rfl⟩⟩⟩

theorem Implementation.Prefix.unique {m : Implementation d} (a : m.Prefix n s) (b : m.Prefix n t) :
    s = t :=
  Option.some.inj (((m.cursor _ _).mp a).symm.trans ((m.cursor _ _).mp b))

end JsProof.Test262.AsyncEdgeComposition
