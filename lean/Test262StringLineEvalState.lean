import Test262StringLineEvalText
import Test262ReferenceMissingState
import Test262RealmNames

/-!
Eval code with a variable statement is admitted only inside the callback. In a non-strict call the binding is created in the caller's frame, and in a strict call it is created in the eval frame. The unresolvable initializer aborts before assignment. Preserve the new ReferenceError and inspect its inherited constructor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringLineEval
open Values (Text)
open GeneratorMeta (V ascii str key unpack repack)
open AnnexProperty (allowed permit)
open LiteralSpace (isLine)
open BranchSyntaxEval (space skip skip_gap)
open Objects.Compound
open ReferenceMissing (Heap Reply ctx initial callback raise make)
open WithEval (globalScope)

def scope : ReferenceMissing.Scope := .frame 1::callback

/-- Direct eval inside the assertion callback sees its own lexical
scope, then the callback's variable environment, then the global. -/
def frame (strict : Bool) : Nat := if strict then 1 else 0

def declareX (strict : Bool) : Env.Context Unit :=
  {ctx "x" strict with load := fun _ i => if i = frame strict then some .undef else none}

theorem owner (strict : Bool) (h : Heap) :
    Env.Resolves (declareX strict) h scope (.normal (some (.frame (frame strict))),h) ∧
    Env.read (declareX strict) h (some (.frame (frame strict))) =
      some (.normal (.frame (frame strict),.undef),h) := by
  cases strict <;> exact ⟨Env.resolve_iff.mp rfl,rfl⟩

theorem ownership (strict : Bool) : frame strict ≠ (if strict then 0 else 1) := by
  cases strict <;> decide

theorem names : Realm.available "x" = true ∧ Realm.available "asdf" = true ∧
    Realm.available "ghjk" = true := ⟨rfl,rfl,rfl⟩

def Missing (strict : Bool) (h : Heap) :=
  Env.Resolves (ctx "asdf" strict) h scope (.normal none,h)

theorem absent (strict : Bool) : Missing strict initial := by
  cases strict <;> exact Env.resolve_iff.mp rfl

/-- Resolve the LHS before GetValue of the initializer. No continuation
after the failed read can write x or touch the second statement. -/
def evaluate (strict : Bool) (h : Heap)
    (later : V → Heap → Option (Objects.Outcome Unit V)) : Option Reply := do
  let h ← WithEval.claim (declareX strict) scope (.frame (frame strict)) h
  let (.throwValue v,t) ← ReferenceMissing.member strict "asdf" scope h later | none
  pure (.thrown v,t)

theorem stops {strict : Bool} {h : Heap} (miss : Missing strict h)
    (later : V → Heap → Option (Objects.Outcome Unit V)) :
    evaluate strict h later = some (raise .reference h) :=
  repack (WithEval.claim_iff.mpr (owner strict h).1)
    (repack (ReferenceMissing.contrast miss later).2 rfl)

def interpret (direct strict : Bool) (p : Term) (h : Heap) : Option Reply := do
  guard direct
  match p with
  | .unit u => pure (.normal (.primitive (.text [u])),h)
  | .separated => evaluate strict h (fun _ _ => none)

def parseText (s : Text) : Option (EvalResult.Decoded Term) :=
  (decode s).map (.body false ·)

def engine : EvalResult.Engine Term Heap := ⟨parseText,interpret⟩

def caller : Term → ReferenceMissing.Scope
  | .unit _ => [globalScope]
  | .separated => callback

def result (p : Term) (h : Heap) : Reply :=
  match p with
  | .unit u => (.normal (.primitive (.text [u])),h)
  | .separated => raise .reference h

def perform (strict : Bool) (s : Text) (h : Heap) :=
  EvalResult.perform engine true ⟨strict,true⟩ (.primitive (.text s)) h

theorem denied (strict : Bool) (s : Text) (h : Heap) :
    EvalResult.perform engine false ⟨strict,true⟩ (.primitive (.text s)) h = none := rfl

theorem carried {strict : Bool} {s t} (parsed : Parsed s t) :
    EvalResult.Performs engine true ⟨strict,true⟩ (.primitive (.text s)) initial
      (result t initial).1 (result t initial).2 := by
  have code : engine.parse s = some (.body false t) := by
    change parseText s = _
    rw [parseText,decode_iff.mpr parsed];rfl
  cases t with
  | unit u =>
    exact EvalResult.Performs.complete (c := .normal (.primitive (.text [u])))
      rfl rfl code rfl
  | separated =>
    have ran : interpret true ((EvalResult.Site.mk strict true).strict false) .separated initial =
        some (raise .reference initial) := repack (permit rfl) (stops (absent _) _)
    exact EvalResult.Performs.complete (c := (raise .reference initial).1)
      rfl rfl code ran

def invoke (strict : Bool) (t : Term) (s : Text) : Option Reply := do
  let (.object 2,h) ← WithEval.fetch (ctx "eval" strict) (caller t) globalScope initial | none
  perform strict s h

theorem invoked (strict : Bool) (seen : Parsed s t) :
    invoke strict t s = some (result t initial) := by
  have fetch : WithEval.fetch (ctx "eval" strict) (caller t) globalScope initial =
      some (.object 2,initial) := by cases strict <;> cases t <;> rfl
  exact repack fetch (EvalResult.perform_iff.mpr (carried seen))

def observed (strict : Bool) (s : Text) : Option Heap := do
  let (.object requested,h) ← WithEval.fetch (ctx "ReferenceError" strict)
    [globalScope] globalScope initial | none
  let (.object 2,u) ← WithEval.fetch (ctx "eval" strict) callback globalScope h | none
  let (.thrown (.object i),t) ← perform strict s u | none
  let (.normal ctor,last) ← ReferenceMissing.get t i "constructor" | none
  guard (ctor = .object requested)
  pure last

theorem caught (strict : Bool) (seen : Parsed s .separated) :
    observed strict s = some (make .reference initial).2 := by
  have expected : WithEval.fetch (ctx "ReferenceError" strict)
      [globalScope] globalScope initial = some (.object 3,initial) := by cases strict <;> rfl
  have callee : WithEval.fetch (ctx "eval" strict) callback globalScope initial =
      some (.object 2,initial) := by cases strict <;> rfl
  have ran : perform strict s initial = some (raise .reference initial) :=
    EvalResult.perform_iff.mpr (carried seen)
  exact repack expected (repack callee (repack ran
    (repack (ReferenceMissing.observed (e := .reference) (h := initial) rfl)
      (repack (permit rfl) rfl))))

theorem unchanged : (make .reference initial).2.node 0 = some ReferenceMissing.global ∧
    ReferenceMissing.global.own (key "x") = none := ⟨rfl,rfl⟩

end JsProof.Test262.StringLineEval
