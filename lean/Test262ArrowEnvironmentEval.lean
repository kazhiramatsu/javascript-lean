import Test262ArrowEnvironmentState

/-!
Direct evaluation performs the intrinsic lookup, rescans the supplied
literal, enters a fresh lexical record, and returns to the old caller.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ArrowEnvironment
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open AnnexProperty (allowed permit)
open GeneratorMeta (fn hidden)
open EvalScopes (State Record Chain Memory Store variableSlot initial globalThis withScope
  withObject evaluator global context lookupValue lookupValue_iff Resolved)
open Objects.Compound
open EvalResult (Engine Site perform)

abbrev Step := Bool → Code → World → Option (V × World)

def entering (w : World) (code : Code) (frame : Nat) : World :=
  {w with scope := w.scope.enter frame true, entered := code :: w.entered}

def engine (step : Step) (frame : Nat) : Engine Code World where
  parse := decode
  eval := fun direct strict code w => do
    guard direct
    let (v,t) ← step strict code (entering w code frame)
    pure (.normal v,t.restore w.scope)

def direct (step : Step) (frame : Nat) (w : World) (strict : Bool) (source : Text) :
    Option (V × World) := do
  let t ← w.readObject strict "eval" global evaluator
  let (.normal v,u) ← perform (engine step frame) true ⟨strict,true⟩
      (.primitive (.text source)) t | none
  pure (v,u)

theorem direct_iff {step frame w strict source v u} :
    direct step frame w strict source = some (v,u) ↔
      ∃ t, Reads w strict "eval" global evaluator t ∧
        EvalResult.Performs (engine step frame) true ⟨strict,true⟩
          (.primitive (.text source)) t (.normal v) u := by
  constructor
  · intro ok
    obtain ⟨t,called,ok⟩ := unpack ok
    obtain ⟨⟨c,h⟩,ran,ok⟩ := unpack ok
    cases c with
    | normal _ => cases ok; exact ⟨t,readObject_iff.mp called,EvalResult.perform_iff.mp ran⟩
    | _ => cases ok
  · rintro ⟨_,found,ran⟩
    exact repack (readObject_iff.mpr found) (repack (EvalResult.perform_iff.mpr ran) rfl)

theorem direct_step {step frame w strict source v u} :
    direct step frame w strict source = some (v,u) ↔
      ∃ t code h, Reads w strict "eval" global evaluator t ∧
        decode source = some (.body false code) ∧
        step strict code (entering t code frame) = some (v,h) ∧ u = h.restore t.scope := by
  constructor
  · intro ok
    obtain ⟨t,called,ok⟩ := unpack ok
    obtain ⟨⟨c,h⟩,ran,ok⟩ := unpack ok
    obtain ⟨_,_,ran⟩ := unpack ran
    obtain ⟨body,decodedBody,ran⟩ := unpack ran
    obtain ⟨code,_,rfl,_⟩ := decoded decodedBody
    obtain ⟨⟨e,a⟩,ran,endEq⟩ := unpack ran
    obtain ⟨_,_,ran⟩ := unpack ran
    obtain ⟨⟨x,b⟩,run,ran⟩ := unpack ran
    cases ran
    cases endEq
    cases ok
    refine ⟨_,_,_,readObject_iff.mp called,decodedBody,?_,rfl⟩
    change step (strict || false) _ _ = _ at run
    cases strict <;> exact run
  · rintro ⟨t,code,h,found,decodedBody,run,rfl⟩
    rw [direct_iff]
    refine ⟨t,found,.complete rfl rfl decodedBody (c := .normal v) ?_⟩
    cases strict <;> exact repack (permit rfl) (repack run rfl)

def literal (v : V) : WithEval.RHS Memory := fun h => some (v,h)

def assignGlobal (w : World) (strict : Bool) (name : String) (rhs : WithEval.RHS Memory) :
    Option (V × World) := do
  let (v,h) ← WithEval.assign (context name strict) w.scope.chain global rhs w.scope.heap
  pure (v,w.move h)

theorem assignGlobal_iff {w strict name rhs v t} :
    assignGlobal w strict name rhs = some (v,t) ↔
      ∃ h, WithEval.Assigned (context name strict) w.scope.chain global rhs w.scope.heap v h ∧
        t = w.move h := by
  constructor
  · intro ok
    obtain ⟨⟨_,h⟩,ran,ok⟩ := unpack ok
    cases ok
    exact ⟨h,WithEval.assign_iff.mp ran,rfl⟩
  · rintro ⟨_,ran,rfl⟩
    exact repack (WithEval.assign_iff.mpr ran) rfl

def localStep : Step
  | _,.receiver,w => some (w.scope.receiver,w)
  | strict,.make,w => some (w.create strict .receiver)
  | strict,.assign n,w => assignGlobal w strict "a" (literal (num n))
  | _,.invoke,_ => none

theorem eval_this {frame w strict source t}
    (called : Reads w strict "eval" global evaluator t)
    (parsed : decode source = some (.body false .receiver)) :
    direct localStep frame w strict source =
      some (w.scope.receiver,{t with entered := .receiver :: t.entered}) := by
  obtain ⟨h,found,rfl⟩ := called
  exact direct_step.mpr ⟨_,_,_,⟨h,found,rfl⟩,parsed,rfl,rfl⟩

theorem eval_arrow {frame w strict source t}
    (called : Reads w strict "eval" global evaluator t)
    (parsed : decode source = some (.body false .make)) :
    ∃ v h a, direct localStep frame w strict source = some (v,h) ∧
      h.latest = some a ∧ v = .object a.id ∧ a.receiver = w.scope.receiver ∧
      a.chain = .frame frame :: w.scope.chain ∧ h.scope.chain = w.scope.chain := by
  obtain ⟨h,found,rfl⟩ := called
  let u := entering (w.move h) .make frame
  let result := u.create strict .receiver
  obtain ⟨a,obj,stored,_,_,chain,receiver,_⟩ := created u strict .receiver
  exact ⟨result.1,result.2.restore (w.move h).scope,a,
    direct_step.mpr ⟨_,_,_,⟨h,found,rfl⟩,parsed,rfl,rfl⟩,
    stored,obj,receiver,chain,rfl⟩

end JsProof.Test262.ArrowEnvironment
