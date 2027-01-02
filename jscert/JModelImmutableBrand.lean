import JModelImmutableMachine
import Test262BufferBrand

/-!
Method entry distinguishes missing slots, shared and detached receivers.
Bound and length callbacks are arbitrary programs, including programs
without a continuation. Each rejected receiver leaves their state alone.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.ImmutableBrand
open Test262 Test262.BufferBrand Objects Objects.Buffers Objects.Buffers.Lock
open Flow.Linear (Code effect)
open AsyncMachine (Ends)

variable {S : Type} {s t : S} {m : Method} {x : Origin} {o : Observation}
  {v : Objects.Completion Objects.Value} {b : Option Buffer}

structure Hooks (S : Type) where
  bounds : Nat → Code S (Objects.Completion Objects.Value)
  length : Buffer → Code S (Objects.Completion Objects.Value)

def dispatch (h : Hooks S) (m : Method) (b : Option Buffer) :
    Code S (Objects.Completion Objects.Value) :=
  .read fun _ => match Lock.enter m b with
    | .denied _ => .done .typeError
    | .observed flag => .done (.normal (flagValue flag))
    | .bounds n => h.bounds n
    | .length block => h.length block

def hooks (f : Coercions S) : Hooks S :=
  ⟨fun i => .action (fun w => some (f.bounds i w)) "slice boundary",
   fun block => .action (fun w => some (f.length block w)) "transfer length"⟩

theorem invokes {f : Coercions S} :
    Ends (dispatch (hooks f) m b) s v t ↔ invoke f m b s = (v,t) := by
  rw [AsyncMachine.relation,Flow.Linear.runs_iff,dispatch,effect,invoke]
  cases Lock.enter m b <;> simp only [hooks,effect,Flow.Linear.action,Option.some.injEq]

theorem refuses (a : BufferBrand.Attempt m x o) (h : Hooks S) (s : S) :
    Ends (dispatch h m (BufferBrand.lookup o.receiver)) s .typeError s := by
  rw [a.2.1,AsyncMachine.relation,Flow.Linear.runs_iff,dispatch,effect,
    enter_iff.mpr a.2.2.2.2]
  rfl

def one (m : Method) (x : Origin) : Code S Observation :=
  .read fun _ =>
    Flow.Linear.insist (decide (matchesBrand (.byteLength false)
      ((BufferBrand.lookup x.receiver).map Buffer.slots) = false)) <|
    match Lock.enter m (BufferBrand.lookup x.receiver) with
    | .denied why => .done ⟨x,x.receiver,arguments m,why⟩
    | _ => .blocked "expected brand rejection"

theorem one_effect :
    effect (one m x) s = (attempt m x).map (fun a => (a,s)) := by
  rw [one,effect,Flow.Linear.test,attempt]
  cases matchesBrand (.byteLength false) ((BufferBrand.lookup x.receiver).map Buffer.slots) <;>
    cases Lock.enter m (BufferBrand.lookup x.receiver) <;> rfl

theorem observed : Ends (one m x) s o t ↔ BufferBrand.Attempt m x o ∧ s = t := by
  rw [AsyncMachine.relation,Flow.Linear.runs_iff,one_effect,← attempt_iff]
  cases attempt m x with
  | none => exact ⟨fun h => (nomatch h),fun ⟨h,_⟩ => nomatch h⟩
  | some a =>
    change some (a,s) = _ ↔ _
    rw [Option.some.injEq,Option.some.injEq,Prod.mk.injEq]

end JsProof.JSCert.Registered.ImmutableBrand
