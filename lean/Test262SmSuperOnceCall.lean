import Test262SmSuperOnceRead

/-!
The second call runs the base again before BindThisValue fails. The old receiver remains bound, while effects on a distinct fresh object are present in the resulting heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperOnce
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

open SmIntrinsicError (next)
open TryCatch (World)

abbrev propKey := key "prop"
def init (value : Nat) := builder propKey (num value)

def linked (fn base : Nat) (s : State) : Bool :=
  match TargetSuper.parent fn s with
  | (.ok i,_) => decide (i = base)
  | _ => false

theorem linked_iff {fn base s} : linked fn base s = true ↔
    TargetSuper.parent fn s = (.ok base,s) := by
  unfold linked TargetSuper.parent
  cases found : s.heap.node fn with
  | none => exact ⟨(fun h => nomatch h),(fun h => nomatch h)⟩
  | some o =>
    cases o with
    | mk p _ _ =>
      cases p with
      | none => exact ⟨(fun h => nomatch h),(fun h => nomatch h)⟩
      | some x =>
        constructor
        · intro h
          cases (of_decide_eq_true h : x = base)
          rfl
        · intro h;cases h;exact decide_eq_true rfl

-- Both calls follow the same route until BindThisValue, which observes
-- the pre-existing binding. Do not discard the second constructed heap.
def attempt (fn base value : Nat) (s : State) : Option (Nat × Store) := do
  guard (linked fn base s)
  init value s.heap base [] fn

def Prepared (fn base value : Nat) (s : State) (i : Nat) (t : Store) :=
  TargetSuper.parent fn s = (.ok base,s) ∧ Built propKey (num value) s.heap fn i t

theorem attempt_iff {fn base value s i t} :
    attempt fn base value s = some (i,t) ↔ Prepared fn base value s i t := by
  constructor
  · intro ok
    obtain ⟨_,hit,done⟩ := unpack ok
    exact ⟨linked_iff.mp (guarded hit),built_iff.mp done⟩
  · rintro ⟨hit,done⟩
    refine repack (x:=()) ?_ (built_iff.mpr done)
    rw [linked_iff.mpr hit];rfl

def Super (fn base value : Nat) :=
  TargetSuper.Ran fn base (TargetSuper.args []) (init value) fn

theorem Prepared.first {fn base value h i t}
    (step : Prepared fn base value ⟨h,none⟩ i t) :
    Super fn base value ⟨h,none⟩ (.normal i,⟨t,some i⟩) ∧
    TargetSuper.value ⟨t,some i⟩ = (.ok i,⟨t,some i⟩) :=
  ⟨TargetSuper.super_enter (t:=⟨h,none⟩) (xs:=[]) step.1 rfl rfl
    (built_iff.mpr step.2),rfl⟩

theorem Prepared.again {fn base value h old i t}
    (step : Prepared fn base value ⟨h,some old⟩ i t) :
    Super fn base value ⟨h,some old⟩ (.stopped .bindThis .duplicate,⟨t,some old⟩) ∧
    TargetSuper.value ⟨t,some old⟩ = (.ok old,⟨t,some old⟩) :=
  ⟨TargetSuper.super_again (t:=⟨h,some old⟩) (xs:=[]) (self:=i) step.1 rfl rfl
    (built_iff.mpr step.2),rfl⟩

theorem Prepared.fresh {fn base value s i t} (step : Prepared fn base value s i t) :
    s.heap.node i = none ∧ ∃ fresh, Write propKey (num value) fresh i t := by
  obtain ⟨_,_,_,_,absent,_,write⟩ := step.2.effects
  exact ⟨absent,_,write⟩

def duplicate (fn base value : Nat) (h : Store) (i : Nat) : Option Store := do
  let (j,u) ← attempt fn base value ⟨h,some i⟩
  guard (decide (i ≠ j))
  pure u

def Repeated (fn base value : Nat) (h : Store) (i : Nat) (u : Store) :=
  ∃ j, Prepared fn base value ⟨h,some i⟩ j u ∧ i ≠ j

theorem duplicate_iff {fn base value h i u} :
    duplicate fn base value h i = some u ↔ Repeated fn base value h i u := by
  constructor
  · intro ok
    obtain ⟨⟨j,t⟩,call,yes⟩ := unpack ok
    obtain ⟨_,hit,ret⟩ := unpack yes
    cases ret
    exact ⟨j,attempt_iff.mp call,of_decide_eq_true (guarded hit)⟩
  · rintro ⟨j,call,different⟩
    refine repack (attempt_iff.mpr call) ?_
    dsimp only
    refine repack (x:=()) ?_ rfl
    rw [decide_eq_true different];rfl

theorem Repeated.post {fn base value h i u} (ok : Repeated fn base value h i u) :
    Super fn base value ⟨h,some i⟩ (.stopped .bindThis .duplicate,⟨u,some i⟩) ∧
    TargetSuper.value ⟨u,some i⟩ = (.ok i,⟨u,some i⟩) ∧
    ∃ j fresh, i ≠ j ∧ h.node j = none ∧ Write propKey (num value) fresh j u := by
  obtain ⟨j,step,distinct⟩ := ok
  obtain ⟨absent,_,write⟩ := step.fresh
  exact ⟨step.again.1,step.again.2,j,_,distinct,absent,write⟩

end JsProof.Test262.SmSuperOnce
