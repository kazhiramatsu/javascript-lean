import JSourcePipelineForm

/-!
Return values are compared against actual creation and call judgments.
Every initial object and environment record survives. A returned object
address must already have belonged to the input value.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source.Pipeline
open Concrete Typed
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window Typed.Invariant.Control
open Local
attribute [local irreducible] JsProof.JSCert.Concrete.op

open Pipe (Package)
variable {cfg : Input} {st mid after other : St} {caller : Ctx} {recv : E .t_value}
  {ps qs : List Package} {x y z : Flow.Val} {n i : Nat}
  {texts left right : List String}

def Executes (cfg : Input) (caller : Ctx) (recv : E .t_value)
    (st : St) (texts : List String) (x : Flow.Val) (post : St) (y : Flow.Val) :=
  ∃ ps, Pipe.parse texts = some ps ∧ Pipe.Launch cfg caller recv st ps x post y

def Prior (s t : T) :=
  Pipe.Preserved s t ∧
    ∀ k, Bound (s.atN 1) k → getKey (t.atN 1) k = getKey (s.atN 1) k

structure Finished (cfg : Input) (st : St) (texts : List String) (recv : E .t_value)
    (x : Flow.Val) (post : St) (y : Flow.Val) : Prop where
  state : StateOK post.val
  value : Invariant.Value post.val (.val y)
  live : Later st.val post.val
  prior : Prior st.val post.val
  counter : ∀ n, Allocation st.val n → Allocation post.val (n + 5 * texts.length)
  exact : ∀ caller t z, Executes cfg caller recv st texts x t z ↔ t = post ∧ z = y

theorem finish (cfg : Input) (accepted : Pipe.parse texts = some ps)
    (active : Pipe.Active st recv x) :
    ∃ post, Finished cfg st texts recv x post (Pipe.apply ps x) := by
  obtain ⟨n,alloc⟩ := active.basis.state.allocation
  obtain ⟨mid,post,h⟩ := Pipe.launch cfg active alloc ps
  refine ⟨post,h.execution.output.basis.state,h.execution.output.value,
    h.loaded.growth.trans h.execution.growth,h.preserved,?_,?_⟩
  · intro j count
    have same : j = n := index_inj.mp (count.counter.symm.trans alloc.counter)
    rw [same,(Pipe.parse_iff _ _).mp accepted,List.length_map]
    exact h.counter
  · intro caller t z
    constructor
    · rintro ⟨actual,valid,run⟩
      have same := Option.some.inj (valid.symm.trans accepted)
      subst actual
      exact (h.iff _ _ _).mp run
    · exact fun pair => ⟨ps,accepted,(h.iff _ _ _).mpr pair⟩

theorem Finished.ran (h : Finished cfg st texts recv x after y) (caller : Ctx) :
    Executes cfg caller recv st texts x after y :=
  (h.exact caller _ _).mpr ⟨rfl,rfl⟩

theorem Executes.outcome (h : Executes cfg caller recv st texts x after y)
    (accepted : Pipe.parse texts = some ps) (active : Pipe.Active st recv x) :
    y = Pipe.apply ps x ∧ Finished cfg st texts recv x after y := by
  obtain ⟨post,done⟩ := finish cfg accepted active
  obtain ⟨rfl,rfl⟩ := (done.exact _ _ _).mp h
  exact ⟨rfl,done⟩

theorem no_escape (run : Executes cfg caller recv st texts x after (.object i))
    (active : Pipe.Active st recv x) :
    x = .object i ∧ IsObj (getObj st.val (loc i)) ∧
      getObj after.val (loc i) = getObj st.val (loc i) := by
  obtain ⟨ps,parsed,ran⟩ := run
  have actual : Executes cfg caller recv st texts x after (.object i) := ⟨ps,parsed,ran⟩
  obtain ⟨value,done⟩ := actual.outcome parsed active
  have original := ((object_iff ps x i).mp value.symm).2
  have valid := active.value
  rw [original] at valid
  have live : IsObj (getObj st.val (loc i)) := by
    cases valid with
    | object found => exact found
    | primitive h => cases h
  exact ⟨original,live,done.prior.1 _ live⟩

end JsProof.JSCert.Source.Pipeline

#print axioms JsProof.JSCert.Source.Pipeline.finish
#print axioms JsProof.JSCert.Source.Pipeline.Finished.ran
#print axioms JsProof.JSCert.Source.Pipeline.Executes.outcome
#print axioms JsProof.JSCert.Source.Pipeline.no_escape
