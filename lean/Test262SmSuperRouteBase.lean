import Test262SmSuperRouteRead

/-!
GetNewTarget compares the actual target with the first argument before the ordinary base writes calledBase. The extra derived layer checks both incoming arguments again before super.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperRoute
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

open Objects.Proxies
open SmSuperDispatch (Form)

open SmSuperSpread (writes)

-- At an intermediate constructor the this slot has not yet been
-- initialized. At the base it already contains the fresh receiver.
def validates (expected : Nat) (env : CallTarget.Frame) :=
  match env.args,CallTarget.getNewTarget [some env] with
  | [.object target,one],some (.object current) =>
    decide (target = current) && Properties.same one (num expected)
  | _,_ => false

def Validated (expected : Nat) (env : CallTarget.Frame) :=
  ∃ t one, env.args = [.object t,one] ∧ CallTarget.getNewTarget [some env] = some (.object t) ∧
    Properties.same one (num expected) = true

theorem validates_iff {e frame} : validates e frame = true ↔ Validated e frame := by
  cases frame with
  | mk f r xs n =>
    constructor
    · intro ok
      cases xs with
      | nil => cases ok
      | cons x xs =>
        cases xs with
        | nil => cases x <;> cases ok
        | cons v xs =>
          cases xs with
          | cons => cases x <;> cases ok
          | nil =>
            cases x with
            | object i =>
              cases n with
              | none => cases ok
              | some t =>
                obtain ⟨eq,hit⟩ := Bool.and_eq_true_iff.mp ok
                cases (of_decide_eq_true eq : i = t)
                exact ⟨_,_,rfl,rfl,hit⟩
            | _ => cases ok
    · rintro ⟨t,one,args,current,matchOne⟩
      cases args;cases n with
      | none => cases current
      | some i =>
        cases current
        exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl,matchOne⟩

def code (e f n : Nat) (xs : List V) : FunctionNew.Base.Body Unit := fun i h => do
  guard (validates e (CallTarget.enter f n xs (some i)))
  SmSuperOnce.body writes (flag true) i h

def plain (e : Nat) : Build := TargetSuper.build (code e)

def Built (e : Nat) (h : Store) (f : Nat) (xs : List V) (n i : Nat) (t : Store) :=
  FunctionNew.Base.Constructed deny (code e f n xs) 0 n h.nodes.length h (.normal (.object i),t)

theorem plain_iff {e h f xs n i u} :
    plain e h f xs n = some (i,u) ↔ Built e h f xs n i u := by
  unfold plain TargetSuper.build
  constructor
  · intro done
    refine FunctionNew.Base.construct_iff.mp ?_
    cases ran : FunctionNew.Base.construct deny (code e f n xs) 0 n h.nodes.length h with
    | none => rw [ran] at done;cases done
    | some out =>
      rw [ran] at done
      cases out with
      | mk c t =>
        cases c with
        | normal a => cases a <;> cases done;rfl
        | _ => cases done
  · intro ran
    rw [FunctionNew.Base.construct_iff.mpr ran];rfl

theorem Built.post {e h f xs n i t} (ok : Built e h f xs n i t) :
    Validated e (CallTarget.enter f n xs (some i)) ∧
    ∃ proto u, Get deny h n (key "prototype") (.object n) h.nodes.length (.normal proto,h) ∧
      h.allocate (FunctionNew.Base.fresh 0 proto) = (i,u) ∧ h.node i = none ∧
      SmSuperOnce.Write writes (flag true) u i t := by
  have extract : ∀ out, FunctionNew.Base.Constructed deny (code e f n xs) 0 n h.nodes.length h out →
      out = (.normal (.object i),t) →
      Validated e (CallTarget.enter f n xs (some i)) ∧
      ∃ proto u, Get deny h n (key "prototype") (.object n) h.nodes.length (.normal proto,h) ∧
        h.allocate (FunctionNew.Base.fresh 0 proto) = (i,u) ∧ h.node i = none ∧
        SmSuperOnce.Write writes (flag true) u i t := by
    intro out actual equal
    cases actual with
    | entered read allocated action =>
      obtain ⟨_,checked,wrote⟩ := unpack action
      obtain ⟨_,effect,rfl⟩ := SmSuperOnce.body_iff.mp wrote
      cases equal
      cases SmSuperDispatch.unchanged read
      exact ⟨validates_iff.mp (guarded checked),_,_,read,allocated,
        (FunctionNew.Base.entered_at allocated).1,effect⟩
    | _ => cases equal
  exact extract _ ok rfl

def intermediate (outer inner p : Nat) : Build := fun h f xs n => do
  guard (validates outer (CallTarget.enter f n xs none))
  guard (SmSuperOnce.linked f p ⟨h,none⟩)
  plain inner h p xs n

def Through (outer inner p : Nat) (h : Store) (f : Nat) (xs : List V) (n i : Nat) (t : Store) :=
  Validated outer (CallTarget.enter f n xs none) ∧
  TargetSuper.parent f ⟨h,none⟩ = (.ok p,⟨h,none⟩) ∧ Built inner h p xs n i t

theorem through_iff {outer inner p h f xs n i t} :
    intermediate outer inner p h f xs n = some (i,t) ↔ Through outer inner p h f xs n i t := by
  constructor
  · intro ok
    obtain ⟨_,hit,rest⟩ := unpack ok
    obtain ⟨_,parent,done⟩ := unpack rest
    exact ⟨validates_iff.mp (guarded hit),SmSuperOnce.linked_iff.mp (guarded parent),plain_iff.mp done⟩
  · rintro ⟨hit,parent,done⟩
    refine repack (x:=()) ?_ (repack (x:=()) ?_ (plain_iff.mpr done))
    · rw [validates_iff.mpr hit];rfl
    · rw [SmSuperOnce.linked_iff.mpr parent];rfl

theorem Through.received {outer inner p h f xs n i t} (ok : Through outer inner p h f xs n i t) :
    Validated inner (CallTarget.enter p n xs (some i)) ∧
    TargetSuper.Ran f p (TargetSuper.args xs) (plain inner) n ⟨h,none⟩ (.normal i,⟨t,some i⟩) :=
  ⟨ok.2.2.post.1,TargetSuper.super_enter (t:=⟨h,none⟩) (xs:=xs) ok.2.1 rfl rfl
    (plain_iff.mpr ok.2.2)⟩

end JsProof.Test262.SmSuperRoute
