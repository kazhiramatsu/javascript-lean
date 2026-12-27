import Test262CompletionFlowRead

/-!
Derived monotonicity for statement lists, switch arms and all
four iteration forms. A successful smaller interpretation leaves
exactly the same data, effects and exit when its nested interpretation
or pre-test loop budget grows.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Completions.Flow
open GeneratorMeta (unpack repack)

def Refines (before after : Action) : Prop :=
  ∀ s c t, before s = some (c,t) → after s = some (c,t)

def Grows {α : Type} (before after : α → Action) : Prop :=
  ∀ x, Refines (before x) (after x)

variable {α : Type} {a b : α → Action} {x y : Action}

theorem Listed.refine {xs s c t} (history : Listed a xs s c t) (larger : Grows a b) :
    Listed b xs s c t := by
  induction history with
  | done => exact .done
  | exit hit stop => exact .exit (larger _ _ _ _ hit) stop
  | step first normal _ ih => exact .step (larger _ _ _ _ first) normal ih

theorem sequence_refine (larger : Grows a b) (xs : List α) :
    Refines (sequence a xs) (sequence b xs) :=
  fun _ _ _ ok => ((sequence_iff.mp ok).refine larger).replay

theorem switch_refine (larger : Grows a b) (v : Scalar) (cases : List (Clause α)) :
    Refines (dispatch a v cases) (dispatch b v cases) := by
  intro s r t ok
  obtain ⟨c,body,eq⟩ := dispatch_iff.mp ok
  exact dispatch_iff.mpr ⟨c,body.refine (fun x _ _ _ h => larger x.2 _ _ _ h),eq⟩

theorem once_refine (larger : Refines x y) (labels : List String) :
    Refines (doOnce labels x) (doOnce labels y) := by
  intro s c t ok
  rw [doOnce] at *
  obtain ⟨⟨r,v⟩,body,rest⟩ := unpack ok
  exact repack (larger _ _ _ body) rest

theorem each_refine (larger : Refines x y) (key : String) (array : Bool)
    (xs : List Scalar) (v : Scalar) :
    Refines (Entries.run ⟨key,array,x⟩ xs v) (Entries.run ⟨key,array,y⟩ xs v) := by
  intro s c t ok
  induction xs generalizing s v with
  | nil => exact ok
  | cons first tail ih =>
    rw [Entries.run] at ok ⊢
    obtain ⟨u,write,ok⟩ := unpack ok
    obtain ⟨⟨r,last⟩,body,ok⟩ := unpack ok
    refine repack write (repack (larger _ _ _ body) ?_)
    dsimp only at ok ⊢
    cases next : r.proceed [] with
    | false => rw [next] at ok; exact ok
    | true => rw [next] at ok; exact ih _ _ ok

theorem round_refine (larger : Refines x y) {test update labels v s edge}
    (ok : (Loop.mk test x update labels).round v s = some edge) :
    (Loop.mk test y update labels).round v s = some edge := by
  rw [Loop.round] at ok ⊢
  obtain ⟨⟨flag,t⟩,read,ok⟩ := unpack ok
  refine repack read ?_
  cases flag with
  | false => exact ok
  | true =>
    dsimp only [ite_eq_left rfl] at ok ⊢
    obtain ⟨⟨r,u⟩,hit,ok⟩ := unpack ok
    exact repack (larger _ _ _ hit) ok

theorem iterations_refine (larger : Refines x y) {test update labels v s n c t}
    (run : Iterations ⟨test,x,update,labels⟩ v s n c t) :
    Iterations ⟨test,y,update,labels⟩ v s n c t := by
  induction run with
  | endAt hit => exact .endAt (round_refine larger hit)
  | next hit _ ih => exact .next (round_refine larger hit) ih

theorem counted_refine (larger : Refines x y) (setup test update)
    {n m : Nat} (le : n ≤ m) :
    Refines (fun s => do
      let u ← Mutation.run setup s
      (Loop.mk test x update []).run n .undef u)
    (fun s => do
      let u ← Mutation.run setup s
      (Loop.mk test y update []).run m .undef u) := by
  intro s c t ok
  obtain ⟨u,entered,ok⟩ := unpack ok
  obtain ⟨k,history,budget⟩ := run_iff.mp ok
  exact repack entered (run_iff.mpr ⟨k,iterations_refine larger history,Nat.le_trans budget le⟩)

end JsProof.Test262.Completions.Flow
