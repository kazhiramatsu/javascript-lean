import Test262SmSuperDepthTower

/-!
All super calls use an explicit empty argument list with the same outer newTarget, including the final ordinary allocation. The inductive certificate constrains each executable Build continuation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperDepth
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open SuperMethod (Scope Environment seek FoundMethod)
open Compound.Property (Hooks Expression)
open SmSuperAccess (constant hooks)
open SmSuperDelete (Finds receiver enter stack)
open Objects.Iteration
open SmSuperHome (Creates creates putMethod)
open SmSuperDelete (ctor superCall method same endCheck)
open SmSuperDispatch (number)
open SmSuperSpread (cls)
open SmTargetCall (loopHead counter)
open SmSuperHome (construct dispatch)

abbrev baseInvoke := TargetSuper.build TargetSuper.noBody

def CreatesOne (h : Store) (target : Nat) :=
  FunctionNew.Base.Constructed deny FunctionNew.noop 0 (target+1) h.nodes.length
    h (.normal (.object h.nodes.length),enter h target)

def Completes (h : Store) (target p : Nat) (f : TargetSuper.Build) :=
  f h (p+1) [] (target+1) = some (h.nodes.length,enter h target)

/-- The outermost newTarget is threaded unchanged. Every distinct
    constructor binds the receiver just once on return. -/
inductive Descent (h : Store) (target : Nat) : Nat → Nat → TargetSuper.Build → Prop where
  | bottom (allocated : CreatesOne h target) (ok : Completes h target 6 baseInvoke) :
      Descent h target 0 6 baseInvoke
  | step (inside : Descent h target n inner f)
      (superCall : TargetSuper.Ran (p+1) (inner+1) (TargetSuper.args []) f (target+1)
       ⟨h,none⟩ (.normal h.nodes.length,⟨enter h target,some h.nodes.length⟩)) :
      Descent h target (n+1) p (TargetSuper.explicit (p+1) (inner+1) f [])

variable {h : Store} {n p target : Nat} {v : Text}

theorem Descent.result {f} (s : Descent h target n p f) :
    CreatesOne h target ∧ Completes h target p f := by
  induction s with
  | bottom a b => exact ⟨a,b⟩
  | step _ ran ih => exact ⟨ih.1,TargetSuper.explicit_done ran []⟩

theorem Chain.descend (s : Chain v h n p)
    (read : Get deny h (target+1) proto (.object (target+1)) h.nodes.length
       (.normal (.object target),h)) :
    ∃ f, Descent h target n p f := by
  induction s with
  | start _ _ _ _ =>
    have new : CreatesOne h target :=
      FunctionNew.Base.returned_primitive (x:=.undef) read rfl rfl
    refine ⟨_,.bottom new ?_⟩
    unfold Completes baseInvoke TargetSuper.build TargetSuper.noBody
    rw [FunctionNew.Base.construct_iff.mpr new]
    rfl
  | @layer k j q _ _ node ih =>
    obtain ⟨f,run⟩ := ih
    have lookup : TargetSuper.parent (q+1) ⟨h,none⟩ = (.ok (j+1),⟨h,none⟩) := by
      unfold TargetSuper.parent
      dsimp only
      rw [node];rfl
    exact ⟨_,.step run (TargetSuper.super_enter lookup rfl rfl run.result.2)⟩

structure Constructed (h : Store) (n p : Nat) : Prop where
  frames : ∃ f, Descent h p n p f ∧ Completes h p p f
  allocate : CreatesOne h p
  fresh : h.node h.nodes.length = none
  receiver : (enter h p).node h.nodes.length = some (SmSuperDelete.receiver p)
  previous : Preserves h (enter h p)

theorem Chain.constructed (s : Chain v h n p) : Constructed h n p := by
  obtain ⟨f,path⟩ := s.descend s.read
  obtain ⟨born,ok⟩ := path.result
  exact ⟨⟨f,path,ok⟩,born,h.allocate_fresh (SmSuperDelete.receiver p),h.node_allocate _,
    fun _ _ prev => Heap.allocate_preserves prev _⟩

end JsProof.Test262.SmSuperDepth
