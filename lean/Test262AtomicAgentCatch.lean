import Test262AtomicAgentCounter

/-!
A catch assigns its status only if the checked wait fails. Earlier conversions and callback effects are retained. The worker never sees a continuation supplied for an actual wait.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AtomicAgent
open Objects.DataViews (Format Span Bytes zeros residue)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open AtomicWaitGate (Layout)
open AtomicCell (Scalar Record Serial)
open AtomicImmediate (area fmt inspected)

open AtomicWaitGate (Poison Declarations Arg Stops)
open AtomicAccess (Fault)

/-- The wait gate records an abrupt callback using its generic poison
tag. The worker projection restores the declared constructor here. -/
structure Bindings where
  definitions : Declarations
  nativeError : Bool
  deriving Repr, Lean.ToExpr

inductive Status where
  | literal (s : Text)
  | named (lead : Text)
  deriving Repr, Lean.ToExpr

def Status.render (env : Bindings) (fault : Fault) : Status → Text
  | .literal s => s
  | .named lead =>
    let name := if env.nativeError && fault == .test262Error then "Error"
      else AtomicWaitGate.errorName fault
    lead ++ ascii name

structure Trial where
  index : Arg
  expected : Arg
  timeout : Arg
  status : Status
  deriving Repr, Lean.ToExpr

def Trial.call (t : Trial) (async : Bool) : AtomicWaitGate.Call :=
  ⟨t.index,.wait async t.expected t.timeout⟩

structure Failure where
  fault : Fault
  history : List AtomicWaitGate.Event
  report : Text

def attempt (async : Bool) (v : View) (env : Bindings) (t : Trial) : Option Failure := do
  let c := t.call async
  guard (c.valid v.layout env.definitions)
  let ⟨.done (.raised fault),events⟩ := c.route v.layout env.definitions | none
  guard (fault ≠ .test262Error ∨ env.nativeError = true)
  pure ⟨fault,events,t.status.render env fault⟩

def Caught (async : Bool) (v : View) (env : Bindings) (t : Trial) (f : Failure) : Prop :=
  (t.call async).valid v.layout env.definitions = true ∧
  Stops v.layout env.definitions (t.call async) (.raised f.fault) f.history ∧
  (f.fault ≠ .test262Error ∨ env.nativeError = true) ∧
  f.report = t.status.render env f.fault

theorem caught_iff : attempt async v env t = some f ↔ Caught async v env t f := by
  constructor
  · intro ok
    unfold attempt at ok
    obtain ⟨_,valid,ok⟩ := unpack ok
    split at ok
    next fault log route =>
      obtain ⟨_,authorized,ok⟩ := unpack ok
      cases ok
      exact ⟨GeneratorMeta.guarded valid,AtomicWaitGate.route_iff.mp route,
        (by rw [guard] at authorized; split at authorized <;> first | assumption | cases authorized),rfl⟩
    next => cases ok
  · rintro ⟨valid,stops,allowed,status⟩
    unfold attempt
    dsimp only
    rw [valid]
    refine repack (show guard true = some () from rfl) ?_
    rw [AtomicWaitGate.route_iff.mpr stops]
    dsimp only
    refine repack (show guard (f.fault ≠ .test262Error ∨ env.nativeError = true) = some ()
      from by rw [guard,ite_eq_left allowed]; rfl) ?_
    rw [← status]
    rfl

theorem Caught.committed {t : Trial} (ok : Caught async v env t f)
    (h : Bytes) (s : S) (mark : AtomicWaitGate.Record S) (resume : AtomicWaitGate.Resume (Bytes × S)) :
    (t.call async).eval v.layout env.definitions
      (fun state event => (state.1,mark state.2 event)) resume (h,s) =
      (.error f.fault,h,f.history.foldl mark s) :=
  ok.2.1.memory resume mark h s

theorem symbol_index (v : View) (async : Bool) (other : Arg) (description : Text) :
    Stops v.layout .both ⟨.symbol (some description),.wait async other other⟩
      (.raised .typeError) [.convert .index] := by
  apply AtomicWaitGate.route_iff.mp
  cases v <;> cases async <;> rfl

theorem symbol_value (v : View) (async : Bool) (other : Arg) (description : Text) :
    Stops v.layout .both ⟨.natural 0,.wait async (.symbol (some description)) other⟩
      (.raised .typeError) [.convert .index,.convert v.layout.valueSlot] := by
  apply AtomicWaitGate.route_iff.mp
  cases v <;> cases async <;> rfl

def View.zero (v : View) : Arg := if v.layout.big then .bigZero else .natural 0

theorem symbol_time (v : View) (async : Bool) (description : Text) :
    Stops v.layout .none ⟨.natural 0,.wait async v.zero (.symbol (some description))⟩
      (.raised .typeError) [.convert .index,.convert v.layout.valueSlot,.convert .timeout] := by
  apply AtomicWaitGate.route_iff.mp
  cases v <;> cases async <;> rfl

theorem timeout_throw (v : View) (async : Bool) (hook : Poison) :
    Stops v.layout .both ⟨.natural 0,.wait async v.zero (.trap hook)⟩
      (.raised .test262Error) [.convert .index,.convert v.layout.valueSlot,.convert .timeout,
        .call .timeout hook hook.args (hook.reason .both)] := by
  apply AtomicWaitGate.route_iff.mp
  cases v <;> cases async <;> rfl

end JsProof.Test262.AtomicAgent
