import FlowLinearSample
import FlowLinearGuard

/-!
Execute an independent sequence of plans and add their actual counts.
A fixed width per successful iteration gives a closed form for the sum.
The split law also applies to batches of heterogeneous widths.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.LinearSweep
open Flow.Linear Flow.Linear.Sample


variable {A B C : Type} {x : Code Unit A} {k : A → Code Unit B}
  {a : A} {b : B} {go : C → Code Unit Nat} {n : Nat} {xs ys : List C} {c : C}

theorem composed : Seen (x.bind k) b ↔ ∃ v, Seen x v ∧ Seen (k v) b := by
  rw [Seen,Flow.VM.execution_iff,Flow.Runs.bind_iff]
  exact ⟨fun ⟨v,⟨⟩,l,r⟩ => ⟨v,Flow.VM.execution_iff.mpr l,Flow.VM.execution_iff.mpr r⟩,
    fun ⟨v,l,r⟩ => ⟨v,(),Flow.VM.execution_iff.mp l,Flow.VM.execution_iff.mp r⟩⟩

theorem done {v : A} : Seen (.done v) a ↔ a = v := by
  rw [Seen,Flow.VM.execution_iff]
  exact ⟨fun finished => by cases finished;rfl,fun eq => by cases eq;exact .done⟩

theorem required {p : Prop} [Decidable p] :
    Seen (Flow.Linear.require p x) a ↔ p ∧ Seen x a := by
  rw [Seen,Flow.VM.execution_iff,require_iff,Seen,Flow.VM.execution_iff]

theorem followed {pre : Code Unit Unit} :
    Seen (pre.bind fun _ => x) a ↔ Seen pre () ∧ Seen x a := by
  rw [composed]
  exact ⟨fun ⟨⟨⟩,l,r⟩ => ⟨l,r⟩,fun ⟨l,r⟩ => ⟨(),l,r⟩⟩

def add (left right : Code Unit Nat) : Code Unit Nat :=
  left.bind fun n => right.bind fun m => .done (n + m)

theorem add_iff {left right : Code Unit Nat} :
    Seen (add left right) n ↔ ∃ i j, Seen left i ∧ Seen right j ∧ n = i + j := by
  rw [add,composed]
  constructor
  · rintro ⟨i,l,last⟩
    obtain ⟨j,r,eq⟩ := composed.mp last
    exact ⟨i,j,l,r,done.mp eq⟩
  · rintro ⟨i,j,l,r,eq⟩;exact ⟨i,l,composed.mpr ⟨j,r,done.mpr eq⟩⟩

def sweep (go : C → Code Unit Nat) : List C → Code Unit Nat
  | [] => .done 0
  | c :: cs => add (go c) (sweep go cs)

theorem split :
    Seen (sweep go (xs ++ ys)) n ↔ Seen (add (sweep go xs) (sweep go ys)) n := by
  induction xs generalizing n with
  | nil =>
    rw [List.nil_append,sweep,add_iff]
    constructor
    · intro tail;exact ⟨0,n,done.mpr rfl,tail,(Nat.zero_add n).symm⟩
    · rintro ⟨i,j,l,r,rfl⟩
      rw [done.mp l,Nat.zero_add];exact r
  | cons c cs ih =>
    rw [List.cons_append,sweep,sweep,add_iff,add_iff]
    constructor
    · rintro ⟨i,j,l,r,rfl⟩
      obtain ⟨u,v,m,t,rfl⟩ := add_iff.mp (ih.mp r)
      exact ⟨i+u,v,add_iff.mpr ⟨i,u,l,m,rfl⟩,t,(Nat.add_assoc ..).symm⟩
    · rintro ⟨i,j,l,r,rfl⟩
      obtain ⟨u,v,h,m,rfl⟩ := add_iff.mp l
      exact ⟨u,v+j,h,ih.mpr (add_iff.mpr ⟨v,j,m,r,rfl⟩),Nat.add_assoc ..⟩

theorem counted {ok : C → Prop} {width : Nat}
    (step : ∀ c i, Seen (go c) i ↔ ok c ∧ i = width) :
    Seen (sweep go xs) n ↔ (∀ c ∈ xs, ok c) ∧ n = xs.length * width := by
  induction xs generalizing n with
  | nil =>
    rw [sweep,done,List.length_nil,Nat.zero_mul]
    exact ⟨fun h => ⟨(fun _ member => nomatch member),h⟩,And.right⟩
  | cons c cs ih =>
    rw [sweep,add_iff,List.length_cons,Nat.succ_mul,Nat.add_comm (cs.length * width)]
    constructor
    · rintro ⟨i,j,l,r,rfl⟩
      obtain ⟨first,rfl⟩ := (step c _).mp l
      obtain ⟨tail,rfl⟩ := ih.mp r
      refine ⟨?_,rfl⟩
      intro d member
      cases member with
      | head => exact first
      | tail _ later => exact tail d later
    · rintro ⟨all,rfl⟩
      exact ⟨_,_,(step c _).mpr ⟨all _ (.head _),rfl⟩,
        ih.mpr ⟨fun d h => all d (.tail _ h),rfl⟩,rfl⟩

end JsProof.Test262.LinearSweep
