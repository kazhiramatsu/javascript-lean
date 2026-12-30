import Test262RegExpExecIdentityDispatch

/-! Run both loops against the same evolving heap. An accepted
result is compared by object identity or null equality. Only an
actual TypeError from the call discharges a throws assertion. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000
namespace JsProof.Test262.RegExpExecIdentity
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpTemplate (text)
open RegExpCallableResult (matchPath)
open RegExpIterator (functionPrototype)
open RegExpExec (execKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open RegExpExecFallback (Atom Expected loop Looped looped start)
open PrimitiveHome (key)
open Strings.Protocol (flags)
open RegExpExecFallback (Expected)

inductive Check where
  | same
  | throws (error : Expected)
  deriving Lean.ToExpr

def path : Check → List Lookup
  | .same => matchPath
  | .throws k => k.path :: matchPath

def holds (v : Objects.Value) : Check → Objects.Completion Objects.Value → Bool
  | .same,.normal w => decide (v = w)
  | .throws k,.typeError => decide (k.id = Expected.typeError.id)
  | _,_ => false

def Correct (v : Objects.Value) : Check → Prop
  | .same => outcome v = .normal v ∧ (v = .primitive .null ∨ ∃ i, v = .object i)
  | .throws k => outcome v = .typeError ∧ k.id = Expected.typeError.id ∧
      v ≠ .primitive .null ∧ ∀ i, v ≠ .object i

theorem correct (ok : holds v expectation (outcome v) = true) : Correct v expectation := by
  cases actual : outcome v with
  | normal w =>
    rw [actual] at ok
    cases expectation with
    | throws => cases ok
    | same =>
      have eq := (identity_iff.mp actual)
      rw [eq.1] at actual
      exact ⟨actual,eq.2⟩
  | typeError =>
    rw [actual] at ok
    cases expectation with
    | same => cases ok
    | throws k => exact ⟨actual,of_decide_eq_true ok,invalid_iff.mp actual⟩
  | throwValue => rw [actual] at ok; cases expectation <;> cases ok

def step (s : Text) (e : Check) (v : Objects.Value) (h : World) : Option World := do
  if resolve h (path e) && Strings.allowed s then
    let x := make h
    if search x.heap x.id flags 3 = some none then
      let (r,t) ← Objects.RegExpMatches.run (library x v getter) x.heap (.object x.id) (text s)
      if holds v e r then some t else none
    else none
  else none

structure Stepped (s : Text) (e : Check) (v : Objects.Value) (h t : World) : Prop where
  loan : Resolved h (path e)
  built : Created h (make h)
  flags : absent (make h)
  heap : t = (make h).heap
  executed : ∀ g : Calls State, Objects.RegExpMatches.Executed
    (library (make h) v g) (make h).heap (.object (make h).id) (text s) (outcome v,t)
  assertion : Correct v e

theorem stepped (ok : step s e v h = some t) : Stepped s e v h t := by
  unfold step at ok
  split at ok
  next yes =>
    obtain ⟨pathOK,valid⟩ := Bool.and_eq_true_iff.mp yes
    dsimp only at ok
    split at ok
    next hit =>
      have missing := search_iff.mpr hit
      have all := unchanged (created h) missing valid v
      rw [Objects.RegExpMatches.run_iff.mpr (all getter)] at ok
      change (if holds v e (outcome v) then some (make h).heap else none) = some t at ok
      split at ok
      next done =>
        cases ok
        exact ⟨resolved pathOK,created h,missing,rfl,all,correct done⟩
      next => cases ok
    next => cases ok
  next => cases ok

structure Program where
  passing : List Atom
  first : Text
  invalid : List Atom
  second : Text
  error : Expected
  deriving Lean.ToExpr

def run (p : Program) := do
  let t ← loop p.passing (step p.first .same) start
  loop p.invalid (step p.second (.throws p.error)) t

def check (p : Program) := (run p).isSome

def Verified (p : Program) :=
  ∃ t u, Looped p.passing (Stepped p.first .same) start t ∧
    Looped p.invalid (Stepped p.second (.throws p.error)) t u

theorem verified (ok : check p = true) : Verified p := by
  unfold check at ok
  cases hit : run p with
  | none => rw [hit] at ok; cases ok
  | some u =>
    obtain ⟨t,left,right⟩ := Assign.bind_some_iff.mp hit
    exact ⟨t,u,looped (fun done => stepped done) left,looped (fun done => stepped done) right⟩

end JsProof.Test262.RegExpExecIdentity
