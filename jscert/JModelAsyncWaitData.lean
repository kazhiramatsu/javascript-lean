import JModelAsyncWaitCell
import JModelAsyncWaitCatch

/-!
Store and read one shared cell. Each mismatch is chosen from the
actual read, including the fractional expected-value conversion in
the second synchronous call. Neither branch registers a waiter.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AsyncWaitData
open Test262 Test262.AtomicAgent
open AtomicImmediate (Answer inspected choose compared clamp Delay)
open Flow.Linear (Code machine fetch)
variable {v : View}

theorem unique {W A : Type} {code : Code W A} {s t u : W} {a b : A}
    (ran : Flow.Runs machine code s a t) :
    Flow.Runs machine code s b u ↔ a = b ∧ t = u := by
  rw [Flow.Linear.runs_iff,Flow.Linear.runs_iff.mp ran,Option.some.injEq,Prod.mk.injEq]

def compare (v : View) (n : Int) (delay : Delay) : Code Nat (AtomicCell.Record × Answer) :=
  (AsyncWaitCell.call v.format ⟨.read true,.discard⟩).bind fun r =>
    fetch (choose (compared v.layout n) r.reply.result delay) fun a => .done (r,a)

theorem inspected_word {n : Int} {w : Nat} {delay : Delay} {a : Answer}
    (choice : choose (compared v.layout n) (inspected v.layout w).reply.result delay = some a) :
    Flow.Runs machine (compare v n delay) w (inspected v.layout w,a) w := by
  rw [compare,Flow.Runs.bind_iff]
  exact ⟨inspected v.layout w,w,
    AsyncWaitCell.call_iff.mpr ⟨rfl,rfl,⟨.read,rfl⟩,rfl⟩,
    AsyncWaitInput.fetch_iff.mpr ⟨a,choice,.done⟩⟩

def store (v : View) : Code Nat Summary :=
  (AsyncWaitCell.call v.format ⟨.write true (v.word 42),.discard⟩).bind fun first =>
    (compare v 0 .infinity).bind fun (second,r) =>
      .done ⟨[spelling v,r.string],[first,second],[]⟩

theorem stored (v : View) : Flow.Runs machine (store v) 0 (writeReport v) 42 := by
  rw [store,Flow.Runs.bind_iff]
  exact ⟨written v,42,AsyncWaitCell.call_iff.mpr ⟨rfl,rfl,(AtomicAgent.stored v).1,rfl⟩,
    Flow.Runs.bind_iff.mpr ⟨_,_,inspected_word (mismatch v .infinity).2,.done⟩⟩

def fractional : Code Nat Summary :=
  let delay := clamp (.ofNat 200)
  (compare .cells 44 delay).bind fun (first,a) =>
    match Objects.ArraySearch.truncate fraction with
    | .natural k =>
      (compare .cells (.ofNat k) delay).bind fun (second,b) =>
        .done ⟨[a.string,b.string],[first,second],[]⟩
    | _ => .blocked "unexpected negative or infinite operand"

theorem decimal : Flow.Runs machine fractional 0 twoMismatches 0 := by
  unfold fractional
  rw [Flow.Runs.bind_iff]
  have order := mismatches (clamp (.ofNat 200))
  refine ⟨_,_,inspected_word order.1,?_⟩
  rw [converted.2.1]
  exact Flow.Runs.bind_iff.mpr ⟨_,_,inspected_word order.2,.done⟩

end JsProof.JSCert.Registered.AsyncWaitData
