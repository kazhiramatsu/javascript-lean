import Test262SmSuperAccessRealm

/-!
PerformEval checks HasSuperBinding on the actual enclosing this environment, before running the inner expression. An empty eval preserves the same heap. Missing input syntax remains unsupported.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperAccess
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open SmSuperSpread (cls)
open SuperMethod (Scope Environment seek FoundMethod)
open Compound.Property (Hooks Expression)


def classify (env : List Environment) : Source → EvalResult.Decoded Scope
  | .empty => .empty
  | .toString =>
    match seek (.eval::env) with
    | none => .syntaxError
    | some scope => .body false scope

def evaluate (direct strict : Bool) (scope : Scope) (h : Store) :
    Option (EvalResult.Completion × Store) := do
  guard (direct && strict == scope.strict)
  let (.normal v,t) ← inherited scope h | none
  pure (.normal v,t)

def engine (env : List Environment) : EvalResult.Engine Scope Store :=
  ⟨fun s => (decode s).map (classify env),evaluate⟩

def site (strict : Bool) : EvalResult.Site := ⟨strict,true⟩
def argument (s : Text) : V := .primitive (.text s)

theorem nested_error_iff {env s} : (engine env).parse s = some .syntaxError ↔
    Parsed s .toString ∧ seek (.eval::env) = none := by
  change (decode s).map (classify env) = _ ↔ _
  constructor
  · intro hit
    obtain ⟨body,raw,err⟩ := Assign.map_some hit
    cases body with
    | empty => cases err
    | toString =>
      refine ⟨decode_iff.mp raw,?_⟩
      unfold classify at err
      cases seen : seek (.eval::env) with
      | none => rfl
      | some scope => rw [seen] at err;cases err
  · rintro ⟨inner,missing⟩
    rw [decode_iff.mpr inner,Option.map_some,classify,missing]

theorem not_recognized {env s} (miss : decode s = none) (strict : Bool) (h : Store) :
    EvalResult.perform (engine env) true (site strict) (argument s) h = none := by
  have absent : (engine env).parse s = none := by
    change (decode s).map (classify env) = none
    rw [miss];rfl
  change ((engine env).parse s).bind _ = none
  rw [absent];rfl

theorem disabled (env s strict h) :
    EvalResult.perform (engine env) false (site strict) (argument s) h = none := rfl

theorem arrow_eval {s} (ok : Parsed s .toString) (x : String) :
    EvalResult.Performs (engine chain) true (site true) (argument s) (heap x)
      (.normal (.object 4)) (heap x) := by
  have read : (engine chain).parse s = some (.body false owner) := by
    change (decode s).map (classify chain) = _
    rw [decode_iff.mpr ok];rfl
  exact EvalResult.Performs.complete (c:=.normal (.object 4)) rfl rfl read rfl

theorem sequence_eval {s} (ok : Parsed s .empty) (x : String) :
    EvalResult.Performs (engine chain) true (site true) (argument s) (heap x)
      (.normal .undef) (heap x) ∧
    inherited owner (heap x) = some (.normal (.object 4),heap x) := by
  refine ⟨.empty (text:=s) rfl rfl ?_,(lexical x).left⟩
  change (decode s).map (classify chain) = _
  rw [decode_iff.mpr ok];rfl

theorem nested_eval {s} (ok : Parsed s .toString) (strict : Bool) :
    EvalResult.Performs (engine (nestedChain strict)) true (site strict) (argument s) localFn
      .syntaxError localFn :=
  .invalid (text:=s) rfl rfl (nested_error_iff.mpr ⟨ok,(ordinary strict).stopped⟩)

end JsProof.Test262.SmSuperAccess
