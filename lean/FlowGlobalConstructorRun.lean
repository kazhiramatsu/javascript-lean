import FlowGlobalConstructorNew

/-!
The probe and new expression resolve the same intrinsic slot.
A successful probe checks only the asserted Boolean. Whether new
throws follows from its actual evaluation. In particular, a type
error from a non-constructor may retain prior array allocation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.GlobalConstructorComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Values (Number)
open Objects (Heap ObjectId)
open GeneratorMeta (V)
open Constructors (Actual Arguments)
open GlobalConstructor (Store Input Payload Created EvaluateNew)
variable {k : Builtin} {args : Input} {vs : List Actual} {n m : Nat}
  {p : GlobalConstructor.Program} {strings : Bool} {out : Objects.Completion ObjectId}

open GlobalConstructor (resolve)

def entry (strings : Bool) (p : GlobalConstructor.Program) : Code Nat Builtin :=
  require ((Properties.intrinsicArity p.name).isSome = true) <|
    fetch (resolve p.name) fun k =>
      require (k.strings = strings) <| (helper k.constructible).bind fun actual =>
        require (actual = p.expected) (.done k)

def run (strings : Bool) (p : GlobalConstructor.Program) :=
  (entry strings p).bind fun k => evaluate k p.args

def Bound (strings : Bool) (p : GlobalConstructor.Program) (k : Builtin) : Prop :=
  (Properties.intrinsicArity p.name).isSome = true ∧ resolve p.name = some k ∧
    k.strings = strings ∧ k.constructible = p.expected

theorem required {A : Type} {x : Code Nat A} {a} {guard : Prop} [Decidable guard] :
    Trace (require guard x) n a m ↔ guard ∧ Trace x n a m :=
  Flow.VM.execution_iff.trans (require_iff.trans (and_congr_right fun _ => Flow.VM.execution_iff.symm))

theorem entry_iff : Trace (entry strings p) n k m ↔ Bound strings p k ∧ n = m := by
  rw [entry,required,Bound]
  cases resolve p.name with
  | none =>
    exact ⟨(fun h => by have bad := trace_iff.mp h.2; cases bad),
      fun h => False.elim (by cases h.1.2.1)⟩
  | some kind =>
    rw [fetch,required,bind_iff]
    constructor
    · rintro ⟨named,dynamic,b,t,probe,finish⟩
      obtain ⟨rfl,rfl⟩ := reflects.mp probe
      obtain ⟨same,tail⟩ := required.mp finish
      obtain ⟨rfl,rfl⟩ := done_iff.mp tail
      exact ⟨⟨named,rfl,dynamic,same⟩,rfl⟩
    · rintro ⟨⟨named,hit,dynamic,same⟩,rfl⟩
      cases hit
      exact ⟨named,dynamic,_,_,reflects.mpr ⟨rfl,rfl⟩,
        required.mpr ⟨same,done_iff.mpr ⟨rfl,rfl⟩⟩⟩

theorem run_iff : Trace (run strings p) n out m ↔
    ∃ k, Bound strings p k ∧ EvaluateNew k p.args n out m := by
  rw [run,bind_iff]
  constructor
  · rintro ⟨_,_,first,second⟩
    obtain ⟨bound,rfl⟩ := entry_iff.mp first
    exact ⟨_,bound,new_iff.mp second⟩
  · rintro ⟨_,bound,run⟩
    exact ⟨_,_,entry_iff.mpr ⟨bound,rfl⟩,new_iff.mpr run⟩

theorem incompatible (bound : Bound strings p k)
    (ran : EvaluateNew k p.args n (p.wanted n) m) : ¬p.throws = p.expected := by
  intro same
  unfold GlobalConstructor.Program.wanted at ran
  have mark := bound.2.2.2.trans same.symm
  cases answer : p.throws with
  | true =>
    rw [answer,ite_eq_left rfl] at ran
    cases ran with
    | rejects _ no => cases no.symm.trans (mark.trans answer)
  | false =>
    rw [answer,ite_eq_right Bool.false_ne_true] at ran
    cases ran with
    | constructs _ yes _ => cases yes.symm.trans (mark.trans answer)

def Verified (strings : Bool) (p : GlobalConstructor.Program) : Prop :=
  ∀ n, Trace (run strings p) n (p.wanted n) (p.finish n)

theorem verified_iff : Verified strings p ↔ GlobalConstructor.Verified strings p := by
  constructor
  · intro ok
    obtain ⟨k,bound,ran⟩ := run_iff.mp (ok 0)
    refine ⟨k,bound.1,bound.2.1,bound.2.2.1,(GlobalConstructor.reflects _).trans
      (congrArg some bound.2.2.2),bound.2.2.2,incompatible bound ran,?_⟩
    intro n
    obtain ⟨j,other,done⟩ := run_iff.mp (ok n)
    cases Option.some.inj (bound.2.1.symm.trans other.2.1)
    exact done
  · rintro ⟨k,name,slot,dynamic,_,same,_,all⟩ n
    exact run_iff.mpr ⟨_,⟨name,slot,dynamic,same⟩,all n⟩

end JsProof.Test262.GlobalConstructorComposition
