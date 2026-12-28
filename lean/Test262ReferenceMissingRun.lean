import Test262ReferenceMissingState

/-!
The observed throw is tested through the inherited constructor or the prototype chain as appropriate. Consecutive catches allocate distinct exceptions. In the direct eval case the exact source and intrinsic identity are checked before PerformEval inherits the caller's strictness.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ReferenceMissing
open Values (Text)
open GeneratorMeta (V key ascii str num fn hidden link unpack repack)
open Objects (Object ObjectId Descriptor)
open Objects.Compound
open WithEval (globalScope)
open EvalResult (Site Engine)
open AnnexProperty (allowed permit)

inductive Body where
  | dynamic | direct | earlier | property
  deriving Lean.ToExpr, DecidableEq

inductive Program where
  | attempt (expected : ErrorKind) (body : Body)
  | catches
  deriving Lean.ToExpr, DecidableEq

def Program.onlyStrict : Program → Bool
  | .catches | .attempt _ .property => false
  | _ => true

def inner := "_8_7_2_1 = 11;"

def evalScope : Scope := .frame 1::callback

def engine : Engine Unit Heap where
  parse text := if text = ascii inner then some (.body false ()) else none
  eval direct strict _ h := do
    guard direct
    assign evalScope strict "_8_7_2_1" (num 11) h

def invoke (strict : Bool) (h : Heap) : Option Reply := do
  let (.object 2,s) ← WithEval.fetch (ctx "eval" strict) callback globalScope h | none
  EvalResult.perform engine true ⟨strict,true⟩ (str inner) s

def unbound (strict : Bool) (x : String) (scope : Scope) (h : Heap) : Option Reply := do
  let (.throwValue v,t) ← member strict x scope h (fun _ _ => none) | none
  pure (.thrown v,t)

def execute (strict : Bool) (h : Heap) : Body → Option Reply
  | .dynamic => invoke strict h
  | .direct => assign callback strict "b" (num 11) h
  | .earlier => passAfter (raise .harness h) (assign callback strict "b" (num 11))
  | .property => unbound strict "x" callback h

def harness (strict : Bool) (expected : ErrorKind) (body : Body) (h : Heap) :
    Option Heap := do
  let (.object requested,s) ← WithEval.fetch (ctx expected.name strict)
    [globalScope] globalScope h | none
  let (.thrown (.object i),t) ← execute strict s body | none
  let (.normal actual,u) ← get t i "constructor" | none
  guard (actual = .object requested)
  pure u

def attempt (strict : Bool) (h : Heap) : Option Heap := do
  let (.thrown (.object i),t) ← unbound strict "object" [globalScope] h | none
  let (.object ctor,s) ← WithEval.fetch (ctx "ReferenceError" strict) [.frame 1,globalScope]
    globalScope t | none
  let (.normal (.object proto),u) ← get s ctor "prototype" | none
  let .true ← Objects.Lineage.contains u i proto | none
  pure u

def run (strict : Bool) : Program → Option Heap
  | .attempt expected body => harness strict expected body initial
  | .catches => do attempt strict (← attempt strict initial)

def requested : Body → ErrorKind
  | .earlier => .harness
  | _ => .reference

def second := (make .reference initial).2
def final := (make .reference second).2

def finish : Program → Heap
  | .attempt _ body => (make (requested body) initial).2
  | .catches => final

def succeeds (strict : Bool) (p : Program) :=
  (!p.onlyStrict || strict) && (run strict p).isSome

def check (p : Program) := succeeds false p && succeeds true p

def strictCheck (p : Program) := p.onlyStrict && succeeds true p

theorem dynamic : EvalResult.Performs engine true ⟨true,true⟩ (str inner) initial
    (raise .reference initial).1 (raise .reference initial).2 :=
  EvalResult.perform_iff.mp rfl

theorem actual {body : Body} {strict : Bool}
    (mode : (Program.attempt e body).onlyStrict = false ∨ strict = true) :
    execute strict initial body = some (raise (requested body) initial) := by
  cases strict <;> cases body <;> first | rfl | rcases mode with m|m <;> cases m

theorem caught (strict) :
    attempt strict initial = some second ∧ attempt strict second = some final ∧
    (make .reference initial).1 ≠ (make .reference second).1 :=
  by cases strict <;> exact ⟨rfl,rfl,by decide⟩

theorem published (strict : Bool) :
    (run strict (.attempt .reference .direct)).isSome = strict ∧
    (run strict (.attempt .reference .dynamic)).isSome = strict := by
  cases strict <;> exact ⟨rfl,rfl⟩

theorem nonstrict :
    let target := global.put (key "b") (.data (num 11) true true true)
    execute false initial .direct = some (.normal (num 11),initial.setNode 0 target) ∧
    execute false initial .dynamic = some (.normal (num 11),
      initial.setNode 0 (global.put (key "_8_7_2_1") (.data (num 11) true true true))) :=
  ⟨rfl,rfl⟩

def Matches : Program → Prop
  | .catches => True
  | .attempt expected body => expected = requested body

theorem succeeds_iff {strict : Bool} {p : Program} :
    succeeds strict p = true ↔ (p.onlyStrict = false ∨ strict = true) ∧ Matches p := by
  cases strict <;> cases p with
  | catches => exact ⟨fun _ => ⟨.inl rfl,trivial⟩,fun _ => rfl⟩
  | attempt e body =>
    cases body <;> cases e <;>
      simp only [succeeds,Program.onlyStrict,Matches,requested] <;> decide +kernel

theorem passed {strict : Bool} {p : Program} (ok : succeeds strict p = true) :
    run strict p = some (finish p) ∧ (finish p).node 0 = some global := by
  obtain ⟨mode,typed⟩ := succeeds_iff.mp ok
  cases p with
  | catches =>
    obtain ⟨first,again,_⟩ := caught strict
    exact ⟨repack first again,rfl⟩
  | attempt expected body =>
    change expected = requested body at typed
    subst expected
    cases strict <;> cases body <;> first | exact ⟨rfl,rfl⟩ | rcases mode with m|m <;> cases m

end JsProof.Test262.ReferenceMissing
