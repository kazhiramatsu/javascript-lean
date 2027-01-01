import FlowKeyedGate

/-!
The boundary of a list of keyed operations is its entire state.
A split can be made after any prefix. A failed prefix prevents
evaluation of every suffix, including an empty one.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedSchedule
open KeyedGate (Trace)
open Flow.Linear
variable {W A B C : Type} {s t : W} {b : B} {a : A} {x : Code W A} {k : A → Code W B}
  {steps : C → Code W Unit} {xs ys : List C}


theorem finish {r : A} : Trace (.done r) s a t ↔ r = a ∧ s = t := by
  rw [Trace,Flow.VM.execution_iff,Flow.Runs.done_iff]

theorem joined : Trace (x.bind k) s b t ↔
    ∃ a u, Trace x s a u ∧ Trace (k a) u b t := by
  rw [Trace,Flow.VM.execution_iff,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨v,u,l,r⟩;exact ⟨v,u,Flow.VM.execution_iff.mpr l,Flow.VM.execution_iff.mpr r⟩
  · rintro ⟨v,u,l,r⟩;exact ⟨v,u,Flow.VM.execution_iff.mp l,Flow.VM.execution_iff.mp r⟩

theorem fetch_iff {v : Option A} : Trace (fetch v k) s b t ↔
    ∃ a, v = some a ∧ Trace (k a) s b t := by
  cases v with
  | none =>
    rw [Trace,trace_iff]
    exact ⟨(fun bad => nomatch bad),fun ⟨_,bad,_⟩ => nomatch bad⟩
  | some y =>
    exact ⟨fun done => ⟨y,rfl,done⟩,fun ⟨_,eq,done⟩ => by cases eq;exact done⟩

theorem checked {p : Prop} [Decidable p] :
    Trace (Flow.Linear.require p x) s a t ↔ p ∧ Trace x s a t := by
  rw [Trace,Flow.VM.execution_iff,require_iff,Trace,Flow.VM.execution_iff]

theorem denied {reason : String} : ¬Trace (W := W) (.blocked reason) s a t := by
  rw [Trace,trace_iff];intro bad;cases bad

def schedule (steps : C → Code W Unit) := Flow.Series.compile steps

theorem append :
    Trace (schedule steps (xs ++ ys)) s () t ↔
    ∃ mid, Trace (schedule steps xs) s () mid ∧ Trace (schedule steps ys) mid () t :=
  Flow.Series.trace_append

theorem prefix_failed (bad : ∀ mid, ¬Trace (schedule steps xs) s () mid) :
    ¬ Trace (schedule steps (xs ++ ys)) s () t := by
  intro ok;obtain ⟨mid,partialRun,_⟩ := append.mp ok;exact bad mid partialRun

theorem execute_eq (one : W → C → Option W) (all : W → List C → Option W)
    (empty : ∀ w, all w [] = some w)
    (next : ∀ w c cs, all w (c::cs) = (one w c >>= fun u => all u cs))
    (law : ∀ w c, store (steps c) w = one w c) :
    store (schedule steps xs) s = all s xs := by
  induction xs generalizing s with
  | nil => exact (empty s).symm
  | cons c cs ih =>
    change store ((steps c).bind fun _ => schedule steps cs) s = _
    rw [store_then,law,next]
    cases one s c with
    | none => rfl
    | some u => exact ih

theorem unique {u : W} (first : Trace x s a t) (second : Trace x s a u) : t = u := by
  have eq := Option.some.inj ((trace_iff.mp first).symm.trans (trace_iff.mp second))
  exact congrArg Prod.snd eq

end JsProof.Test262.KeyedSchedule
