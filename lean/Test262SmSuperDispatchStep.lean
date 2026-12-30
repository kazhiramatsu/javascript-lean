import Test262SmSuperDispatchObserve

/-!
All class declarations, prototype changes and observations are interpreted in program order. Reuse the assertion heap across caught exceptions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperDispatch
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)



open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open TargetSuper (State Build)

def free (s : RealmState) (x : String) : Bool := (s.lookup x).isNone

def step (s : RealmState) : Action → Option RealmState
  | .base x n => do
    guard (free s x)
    pure (s.insert x TargetSuper.origin (.base n))
  | .child x y m => do
    guard (free s x)
    let (p,h) ← inheritFrom s y
    pure (({s with heap:=h} : RealmState).insert x p (.child m))
  | .change x y => reparent s x y
  | .expectType x => raisesType s x
  | .compare x n => compare s x n

inductive Step (s : RealmState) : Action → RealmState → Prop where
  | base : free s x = true →
      Step s (.base x n) (s.insert x TargetSuper.origin (.base n))
  | child : free s x = true → reference s y = some v →
      ClassDefinition.Selected (heritage s) s.heap v (.normal p,h) →
      Step s (.child x y m) (({s with heap:=h} : RealmState).insert x p (.child m))
  | change : Reparented s x y t → Step s (.change x y) t
  | expectType : Rejects s x t → Step s (.expectType x) t
  | compare : Observed s x n t → Step s (.compare x n) t

theorem step_iff {s a t} (ready : Ready s.errors) : step s a = some t ↔ Step s a t := by
  constructor
  · intro ok
    cases a with
    | base =>
      obtain ⟨_,allowed,done⟩ := unpack ok
      cases done
      exact .base (ScopeEval.allowed allowed)
    | child =>
      obtain ⟨_,allowed,rest⟩ := unpack ok
      obtain ⟨⟨_,_⟩,hit,done⟩ := unpack rest
      cases done
      obtain ⟨_,read,selected⟩ := inherits_iff.mp hit
      exact .child (ScopeEval.allowed allowed) read selected
    | change => exact .change (reparent_iff.mp ok)
    | expectType => exact .expectType ((reject_iff ready).mp ok)
    | compare => exact .compare (observed_iff.mp ok)
  · intro ok
    cases ok with
    | base free => refine repack (x:=()) ?_ rfl;rw [free];rfl
    | child free found selected =>
      refine repack (x:=()) ?_ (repack (inherits_iff.mpr ⟨_,found,selected⟩) rfl)
      rw [free];rfl
    | change hit => exact reparent_iff.mpr hit
    | expectType hit => exact (reject_iff ready).mpr hit
    | compare hit => exact observed_iff.mpr hit

def cost : Action → Nat
  | .expectType _ | .compare _ _ => 1
  | _ => 0

theorem Step.effects {s a t} (st : Step s a t) (ready : Ready s.errors) :
    Ready t.errors ∧ t.probes = s.probes + cost a := by
  cases st with
  | base | child => exact ⟨ready,rfl⟩
  | change eq =>
    obtain ⟨_,_,_,_,_,_,_,rfl⟩ := eq
    exact ⟨ready,rfl⟩
  | expectType eq =>
    obtain ⟨_,_,_,use,_,test,rfl⟩ := eq
    exact ⟨fun _ _ h => test.effects.2.2 _ _ (ready _ _ h),congrArg Nat.succ (use_errors use).2⟩
  | compare eq =>
    obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := eq
    exact ⟨ready,rfl⟩

def run (s : RealmState) : Program → Option RealmState
  | [] => some s
  | a::p => do run (← step s a) p

inductive Steps : RealmState → Program → RealmState → Prop where
  | done : Steps s [] s
  | more : Step s a t → Steps t p u → Steps s (a::p) u

theorem run_iff {s p t} (ready : Ready s.errors) : run s p = some t ↔ Steps s p t := by
  induction p generalizing s with
  | nil => exact ⟨fun h => by cases h;exact .done,fun h => by cases h;rfl⟩
  | cons a p ih =>
    constructor
    · intro ok
      obtain ⟨_,first,last⟩ := unpack ok
      have st := (step_iff ready).mp first
      exact .more st ((ih (st.effects ready).1).mp last)
    · intro ok
      cases ok with
      | more st seq =>
        exact repack ((step_iff ready).mpr st) ((ih (st.effects ready).1).mpr seq)

end JsProof.Test262.SmSuperDispatch
