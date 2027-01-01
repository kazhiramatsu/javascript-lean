import FlowPlan
import ObjectAssign

/-!
An optional result can be compared with a plan at any point in a larger
program. Both directions matter. With no reference result the plan must
have no terminating derivation, even after an effectful prefix.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow

structure Corresponds (sys : System W Q R) (s : W) (plan : Plan W Q R A)
    (source : Option B) (project : B → A × W) : Prop where
  forward : ∀ b, source = some b → Runs sys plan s (project b).1 (project b).2
  backward : ∀ a t, Runs sys plan s a t → ∃ b, source = some b ∧ project b = (a,t)

namespace Corresponds
variable {W Q R A B C D : Type} {sys : System W Q R} {s t : W}
  {p : Plan W Q R A} {k : A → Plan W Q R C} {obs : Option B}
  {f : B → A × W} {g : D → C × W} {a : A} {b : B}

theorem runs_iff (agree : Corresponds sys s p obs f) :
    Runs sys p s a t ↔ ∃ x, obs = some x ∧ f x = (a,t) := by
  refine ⟨agree.backward _ _,?_⟩
  rintro ⟨x,hit,eq⟩
  have run := agree.forward _ hit
  rw [eq] at run
  exact run

theorem exact_iff :
    Corresponds sys s p obs f ↔ ∀ a t, Runs sys p s a t ↔ obs.map f = some (a,t) := by
  constructor
  · intro agree a t
    rw [agree.runs_iff]
    constructor
    · rintro ⟨x,hit,eq⟩; rw [hit]; exact congrArg some eq
    · exact Objects.Assign.map_some
  · intro eq
    refine ⟨fun x hit => (eq _ _).mpr ?_,fun a t run => Objects.Assign.map_some ((eq _ _).mp run)⟩
    rw [hit]
    rfl

theorem pure (eq : f b = (a,s)) : Corresponds sys s (.done a) (some b) f := by
  apply exact_iff.mpr
  intro x u
  rw [Option.map_some,eq,Runs.done_iff]
  constructor
  · rintro ⟨rfl,rfl⟩; rfl
  · intro same; cases same; exact ⟨rfl,rfl⟩

theorem blocked (why : String) : Corresponds sys s (.blocked why) none f := by
  exact ⟨fun _ bad => (by cases bad),fun _ _ bad => by cases bad⟩

theorem read {next : W → Plan W Q R A} (here : Corresponds sys s (next s) obs f) :
    Corresponds sys s (.read next) obs f :=
  ⟨fun _ eq => .read (here.forward _ eq),
    fun _ _ ran => here.backward _ _ (Runs.read_iff.mp ran)⟩

theorem write {u : W} (here : Corresponds sys u p obs f) :
    Corresponds sys s (.write u p) obs f :=
  ⟨fun _ eq => .write (here.forward _ eq),
    fun _ _ ran => here.backward _ _ (Runs.write_iff.mp ran)⟩

theorem bind {ref : B → Option D} (head : Corresponds sys s p obs f)
    (tail : ∀ x, obs = some x → Corresponds sys (f x).2 (k (f x).1) (ref x) g) :
    Corresponds sys s (p.bind k) (obs.bind ref) g := by
  constructor
  · intro y hit
    obtain ⟨x,first,last⟩ := Objects.Assign.bind_some_iff.mp hit
    exact (head.forward x first).bind ((tail x first).forward y last)
  · intro y u ran
    obtain ⟨x,t,first,last⟩ := Runs.bind_iff.mp ran
    obtain ⟨z,hit,eq⟩ := head.backward x t first
    have step := tail z hit
    rw [eq] at step
    obtain ⟨d,out,same⟩ := step.backward y u last
    exact ⟨d,Objects.Assign.bind_some_iff.mpr ⟨z,hit,out⟩,same⟩

theorem map {lift : B → D} {project : D → A × W}
    (h : Corresponds sys s p obs f)
    (eq : ∀ x, obs = some x → project (lift x) = f x) :
    Corresponds sys s p (obs.map lift) project := by
  constructor
  · intro y hit
    obtain ⟨x,got,rfl⟩ := Objects.Assign.map_some hit
    rw [eq _ got]
    exact h.forward _ got
  · intro a t ran
    obtain ⟨x,got,same⟩ := h.backward _ _ ran
    exact ⟨lift x,by rw [got]; rfl,(eq x got).trans same⟩

end Corresponds
end JsProof.Flow
