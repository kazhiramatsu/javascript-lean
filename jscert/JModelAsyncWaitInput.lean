import JModelPipeline
import FlowLinear
import Test262AtomicImmediate

/-!
The byte-addressed witness is recovered from a real serialized read.
Conversion of the expected value precedes timeout coercion. Matching a
cell with a nonzero delay leaves the immediate branch unsupported.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AsyncWaitInput
open Test262 Test262.AtomicImmediate
open Flow (Runs)
open Flow.Linear (Code fetch machine insist)
variable {W A B : Type} {s t : W} {x : A} {a : B}
  {env : Environment} {q : Query} {w u : Nat} {r : Response}

theorem fetch_iff {k : A → Code W B} {v : Option A} :
    Runs machine (fetch v k) s a t ↔ ∃ x, v = some x ∧ Runs machine (k x) s a t := by
  cases v with
  | none =>
    constructor
    · intro h; cases h
    · rintro ⟨_,bad,_⟩; cases bad
  | some x =>
    exact ⟨fun h => ⟨x,rfl,h⟩,fun ⟨_,eq,h⟩ => by cases eq; exact h⟩

theorem guard_iff {k : Code W A} {b : Bool} :
    Runs machine (insist b k) s x t ↔ b = true ∧ Runs machine k s x t := by
  cases b with
  | false =>
    constructor
    · intro h; cases h
    · rintro ⟨bad,_⟩; cases bad
  | true => exact ⟨fun h => ⟨rfl,h⟩,And.right⟩

abbrev Converted := Int × List Dispatch × Delay

def prepare (env : Environment) (q : Query) : Code Nat Converted :=
  insist (admitted env.layout) <|
    fetch (AtomicCell.integer (fmt env.layout) q.expected) fun n =>
      fetch (invoked env.defs q.timeout) fun (events,v) =>
        fetch v.num fun d => .done (n,events,clamp d)

theorem prepared {n log d} :
    Runs machine (prepare env q) w (n,log,d) u ↔
      admitted env.layout = true ∧ AtomicCell.integer (fmt env.layout) q.expected = some n ∧
        coerce env.defs q.timeout = some (log,d) ∧ w = u := by
  rw [prepare,guard_iff,fetch_iff,coerce_iff]
  constructor
  · rintro ⟨ok,i,val,step⟩
    obtain ⟨⟨events,v⟩,inv,read⟩ := fetch_iff.mp step
    obtain ⟨num,conv,final⟩ := fetch_iff.mp read
    obtain ⟨eq,same⟩ := Flow.Runs.done_iff.mp final
    cases eq
    exact ⟨ok,val,⟨v,num,inv,conv,rfl⟩,same⟩
  · rintro ⟨ok,val,⟨v,num,inv,conv,rfl⟩,rfl⟩
    exact ⟨ok,_,val,fetch_iff.mpr ⟨_,inv,fetch_iff.mpr ⟨_,conv,.done⟩⟩⟩

def read (env : Environment) (q : Query) : Code Nat Response :=
  (prepare env q).bind fun (n,log,d) =>
    .read fun w => fetch (choose (compared env.layout n) ((fmt env.layout).interpret w) d)
      fun ans => .done ⟨log,ans⟩

theorem read_iff : Runs machine (read env q) w r u ↔ Responds env w q r ∧ w = u := by
  rw [read,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨n,log,d⟩,v,before,after⟩
    obtain ⟨valid,converted,coerced,eq⟩ := prepared.mp before
    subst v
    obtain ⟨a,branch,ran⟩ := fetch_iff.mp (Flow.Runs.read_iff.mp after)
    obtain ⟨eq,same⟩ := Flow.Runs.done_iff.mp ran
    subst r
    exact ⟨⟨valid,n,d,converted,coerced,choose_iff.mp branch⟩,same⟩
  · rintro ⟨⟨valid,n,d,expected,timeout,branch⟩,rfl⟩
    exact ⟨(n,r.trace,d),_,prepared.mpr ⟨valid,expected,timeout,rfl⟩,
      .read (fetch_iff.mpr ⟨_,choose_iff.mpr branch,.done⟩)⟩

theorem serial (h : Runs machine (read env q) w r u) (little : Bool)
    (seen : (area env.layout little).read mem = w) :
    w = u ∧ AtomicCell.Serial (fmt env.layout) (area env.layout little)
      [inspected env.layout w] mem mem := by
  obtain ⟨answer,equal⟩ := read_iff.mp h
  exact ⟨equal,(answer.memory little seen).2.1⟩

end JsProof.JSCert.Registered.AsyncWaitInput
