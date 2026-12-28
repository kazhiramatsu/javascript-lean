import Test262IteratorGuardPrepare

/-!
Synchronous consumers stop on the empty generator. A seedless reducer
may also use its sole yielded value directly, with a second step proving
exhaustion. Calling any user callback on further values is out of scope.
Lazy creators stop after capture.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorGuard
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum Atom)
open IteratorPlan (Method Callback)
open Iteration.Guard (Edition Need)
open IteratorPlan (staticRead iterProto hidden)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assignment.Closing (Hooks returnKey)

open Iteration (Record Selection Selected select select_iff)

abbrev End := Outcome Registers Unit

def Request.seedless (r : Request) : Bool :=
  decide (r.method = .reduce) && r.seed.isNone

def terminal (needsValue : Bool) : Objects.Completion (Option V) → Option (Objects.Completion Unit)
  | .normal none => some (if needsValue then .typeError else .normal ())
  | .normal (some _) => none
  | .throwValue e => some (.throwValue e)
  | .typeError => some .typeError

def result (needsValue : Bool) (got : Selection Registers) : Option End := do
  return (← terminal needsValue got.1,got.2)

def finishFirst (cursor : Record) (r : Request) (got : Selection Registers) : Option End := do
  if let .normal (some _) := got.1 then
    guard r.seedless
    let last ← select hooks cursor got.2 (.request 0)
    result false last
  else result r.seedless got

def First (cursor : Record) (r : Request) (got : Selection Registers) (out : End) : Prop :=
  match got.1 with
  | .normal (some _) => r.seedless = true ∧
      ∃ last, Selected hooks cursor got.2 (.request 0) last ∧ result false last = some out
  | _ => result r.seedless got = some out

theorem finish_first_iff {cursor r got out} :
    finishFirst cursor r got = some out ↔ First cursor r got out := by
  obtain ⟨c,h⟩ := got
  cases c with
  | typeError | throwValue => rfl
  | normal item =>
    cases item with
    | none => rfl
    | some x =>
      constructor
      · intro ok
        obtain ⟨_,allowed,rest⟩ := unpack ok
        obtain ⟨_,sel,final⟩ := unpack rest
        exact ⟨guarded allowed,_,select_iff.mp sel,final⟩
      · rintro ⟨allowed,_,sel,final⟩
        have g : (guard r.seedless : Option Unit) = some () := by rw [allowed]; rfl
        exact repack g (repack (select_iff.mpr sel) final)

def continueWith (r : Request) : Iteration.Guard.Prepared Registers → Option End
  | (.throwValue e,t) => some (.throwValue e,t)
  | (.typeError,t) => some (.typeError,t)
  | (.normal (_,cursor),t) => do
    if r.method.suspends then return (.normal (),t)
    let first ← select hooks cursor t (.request 0)
    finishFirst cursor r first

def Continued (r : Request) (out : End) : Iteration.Guard.Prepared Registers → Prop
  | (.throwValue e,t) => (.throwValue e,t) = out
  | (.typeError,t) => (.typeError,t) = out
  | (.normal (_,cursor),t) =>
    if r.method.suspends then (.normal (),t) = out
    else ∃ first, Selected hooks cursor t (.request 0) first ∧ First cursor r first out

theorem continue_iff {r initial out} :
    continueWith r initial = some out ↔ Continued r out initial := by
  obtain ⟨c,h⟩ := initial
  cases c with
  | throwValue | typeError => exact ⟨Option.some.inj,congrArg some⟩
  | normal pair =>
    obtain ⟨n,cursor⟩ := pair
    rw [continueWith,Continued]
    split
    · exact ⟨Option.some.inj,congrArg some⟩
    · constructor
      · intro ok
        obtain ⟨first,chosen,done⟩ := unpack ok
        exact ⟨first,select_iff.mp chosen,finish_first_iff.mp done⟩
      · rintro ⟨first,chosen,done⟩
        exact repack (select_iff.mpr chosen) (finish_first_iff.mpr done)

def execute (ed : Edition) (s : State) (r : Request) : Option End := do
  let f ← prepare s r
  let first ← Iteration.Guard.enter context ed (need r.method) f.heap f.value f.self
  let (status,t) ← continueWith r first
  guard (!t.extra.invalid)
  return (status,t)

def Executed (ed : Edition) (s : State) (r : Request) (out : End) :=
  ∃ f start, prepare s r = some f ∧
    Iteration.Guard.Entered context ed (need r.method) f.heap f.value f.self start ∧
    Continued r out start ∧ out.2.extra.invalid = false

theorem execute_iff {ed s r out} : execute ed s r = some out ↔ Executed ed s r out := by
  constructor
  · intro ok
    obtain ⟨f,setup,tail⟩ := unpack ok
    obtain ⟨first,start,tail⟩ := unpack tail
    obtain ⟨⟨status,t⟩,done,tail⟩ := unpack tail
    obtain ⟨_,valid,eq⟩ := unpack tail
    cases eq
    have ok' := guarded valid
    exact ⟨_,_,setup,Iteration.Guard.enter_iff.mp start,continue_iff.mp done,
      (by cases h : t.extra.invalid; rfl; rw [h] at ok'; cases ok')⟩
  · rintro ⟨f,start,setup,ok,done,valid⟩
    obtain ⟨status,t⟩ := out
    have g : (guard (!t.extra.invalid) : Option Unit) = some () := by
      change t.extra.invalid = false at valid
      rw [valid];rfl
    exact repack setup (repack (Iteration.Guard.enter_iff.mpr ok)
      (repack (continue_iff.mpr done) (repack g rfl)))
end JsProof.Test262.IteratorGuard
