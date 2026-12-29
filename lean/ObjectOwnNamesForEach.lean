import ObjectDenseForEach
import ObjectEnumerateOrdinary

/-!
A dense forEach over the result of Object.getOwnPropertyNames.
CreateArrayFromList is allocated in the model heap. The callback sees
its immutable contents via the DenseForEach cursor. The enclosing
script must keep the temporary array private and never mutate it.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.OwnNames
open Values Enumerate
variable {S : Type}

def decode : List Value → Option (List Datum)
  | [] => some []
  | .primitive (.text s)::xs => (decode xs).map fun tail => .text s :: tail
  | _ => none

theorem decoded {vs xs} (ok : decode vs = some xs) :
    xs.map Value.primitive = vs := by
  induction vs generalizing xs with
  | nil => cases ok; rfl
  | cons v vs ih =>
    cases v with
    | primitive x =>
      cases x with
      | text s =>
        rw [decode] at ok
        cases d : decode vs with
        | none => rw [d] at ok; cases ok
        | some t =>
          rw [d] at ok
          cases ok
          rw [List.map_cons,ih d]
      | _ => cases ok
    | _ => cases ok

def walk (f : DenseForEach.Body S) : Nat → List Datum → S → Option S
  | _,[],s => some s
  | i,x::xs,s => do walk f (i+1) xs (← f i x s)

theorem walked {f : DenseForEach.Body S} {xs s t i}
    (ok : walk f i xs s = some t) : DenseForEach.Traversed f i xs s t := by
  induction xs generalizing i s with
  | nil => cases ok; exact .nil
  | cons x xs ih =>
    rw [walk] at ok
    obtain ⟨u,step,tail⟩ := Assign.bind_some_iff.mp ok
    exact .cons step (ih tail)

def run (a : Arrays.Factory S) (f : DenseForEach.Body (Heap S))
    (h : Heap S) (i : ObjectId) : Option (Heap S) := do
  let o ← h.node i
  let vs := o.ownKeys.filterMap onlyNames
  let xs ← decode vs
  if decide (xs.length ≤ ArraySearch.limit) then
    let (_,t) ← create a h vs
    walk f 0 xs t
  else none

def Passed (a : Arrays.Factory S) (f : DenseForEach.Body (Heap S))
    (h : Heap S) (i : ObjectId) (z : Heap S) : Prop :=
  ∃ xs j t, Created a h (xs.map Value.primitive) j t ∧
    (∀ call box, ∃ out, Enumerates (ordinary a call box) h .names (.object i) out ∧
      out.result = .normal j ∧ out.heap = t) ∧
    DenseForEach.Traversed f 0 xs t z ∧
    ArrayCallback.Executes (DenseForEach.ops f) (DenseForEach.heap 0 xs t true)
      DenseForEach.request
      ⟨.normal .undef,DenseForEach.heap xs.length [] z,DenseForEach.events 0 xs⟩

theorem passed {a : Arrays.Factory S} {f h i z} (ok : run a f h i = some z) : Passed a f h i z := by
  unfold run at ok
  obtain ⟨o,node,ok⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨xs,read,ok⟩ := Assign.bind_some_iff.mp ok
  cases small : decide (xs.length ≤ ArraySearch.limit) with
  | false =>
    rw [ite_eq_right (by rw [small]; intro e; cases e)] at ok
    cases ok
  | true =>
    rw [ite_eq_left small] at ok
    obtain ⟨⟨j,t⟩,made,ok⟩ := Assign.bind_some_iff.mp ok
    have done := walked ok
    refine ⟨xs,j,t,?_,?_,done,done.executed (of_decide_eq_true small)⟩
    · rw [decoded read]
      exact created made
    · intro call box
      refine ⟨⟨.normal j,t,[.effect (.keys i (.normal o.ownKeys)),
        .array (o.ownKeys.filterMap onlyNames) j]⟩,run_iff.mp ?_,rfl,rfl⟩
      rw [names node,observed,made]
      rfl

end JsProof.Objects.OwnNames
