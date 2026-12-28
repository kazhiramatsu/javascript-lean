import Test262ArrowEnvironmentScript

/-!
Exactly one SameValue comparison follows each computation. The strict
case also requires a ReferenceError and successful typeof. Direct calls
are reported in evaluation order, including nested calls.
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

abbrev Mode := Destructuring.Write.Modes

inductive Program where
  | returned (code : Text)
  | nested (inner outer : Text)
  | assigned (source : Text) (n expected : Nat)
  | shadowed (n expected : Nat)
  | implicit (n expected : Nat)
  | forbidden (n : Nat) (expected : Text)
  | delayed (n expected : Nat)
  deriving Repr, Lean.ToExpr

def Program.mode : Program → Mode
  | .assigned .. => .both
  | .forbidden .. => .strict
  | _ => .sloppy

structure Report where
  calls : List Code
  caughtReferenceError : Bool
  value : V
  deriving DecidableEq, Repr

def Program.required : Program → Report
  | .returned _ => ⟨[.make],false,globalThis⟩
  | .nested .. => ⟨[.invoke,.receiver],false,globalThis⟩
  | .assigned _ n e => ⟨[.assign n],false,num e⟩
  | .forbidden _ e => ⟨[],true,.primitive (.text e)⟩
  | .implicit _ e | .delayed _ e | .shadowed _ e => ⟨[],false,num e⟩

def evaluate (strict : Bool) : Program → Option (V × World)
  | .returned src => twice (factoryRealm (.madeByEval src)) strict (.madeByEval src)
  | .nested inner outer =>
    direct (callStep inner) 7 (factoryRealm (.evalInside inner)) strict outer
  | .assigned src n _ =>
    twice (factoryRealm (.writeGlobal src n)) strict (.writeGlobal src n)
  | .shadowed n _ => twice (factoryRealm (.objectScope n)) strict (.objectScope n)
  | .implicit n _ => if strict then none else sloppy n
  | .forbidden n _ => if strict then caught n else none
  | .delayed n _ => if strict then none else parameter n

def observed (p : Program) (v : V) (w : World) : Report :=
  ⟨w.entered.reverse,match p with | .forbidden .. => true | _ => false,v⟩

def execute (strict : Bool) (p : Program) : Option Report := do
  let (v,w) ← evaluate strict p
  pure (observed p v w)

theorem execute_iff {strict p r} :
    execute strict p = some r ↔
      ∃ v w, evaluate strict p = some (v,w) ∧ observed p v w = r := by
  constructor
  · intro ok
    obtain ⟨⟨v,w⟩,step,ok⟩ := unpack ok
    cases ok
    exact ⟨_,_,step,rfl⟩
  · rintro ⟨_,_,step,rfl⟩
    exact repack step rfl

theorem two_calls {inner outer r}
    (ok : execute false (.nested inner outer) = some r) :
    ∃ caller t v, Reads (factoryRealm (.evalInside inner)) false "eval" global evaluator caller ∧
      decode outer = some (.body false .invoke) ∧
      twice (entering caller .invoke 7) false (.evalInside inner) = some (v,t) ∧
      r = ⟨t.entered.reverse,false,v⟩ := by
  obtain ⟨v,w,step,rfl⟩ := execute_iff.mp ok
  obtain ⟨caller,t,bound,decoded,called,rfl⟩ := nested_iff.mp step
  exact ⟨_,_,_,bound,decoded,called,rfl⟩

theorem checked_reference {n e r}
    (ok : execute true (.forbidden n e) = some r) :
    ∃ i w t, runWrite true n = some (.throwValue (.object i),w) ∧
      w.scope.heap.node i = some errorObject ∧
      Env.Resolves (unresolved true) w.scope.heap w.scope.chain (.normal none,t) ∧
      r = ⟨w.entered.reverse,true,str "undefined"⟩ := by
  obtain ⟨v,w,step,rfl⟩ := execute_iff.mp ok
  obtain ⟨i,w,t,threw,brand,missing,rfl,rfl⟩ := checked_throw (n := n) step
  exact ⟨_,_,_,threw,brand,missing,rfl⟩

def Effects (p : Program) := ∀ s, p.mode.includes s = true → execute s p = some p.required

def check (p : Program) : Bool :=
  match p.mode with
  | .strict => decide (execute true p = some p.required)
  | .sloppy => decide (execute false p = some p.required)
  | .both => decide (execute true p = some p.required) &&
    decide (execute false p = some p.required)

theorem check_iff {p : Program} : check p = true ↔ Effects p := by
  unfold check Effects
  cases mode : p.mode with
  | both =>
    rw [Bool.and_eq_true]
    constructor
    · rintro ⟨yes,no⟩ s _
      cases s
      · exact of_decide_eq_true no
      · exact of_decide_eq_true yes
    · intro all
      exact ⟨decide_eq_true (all true rfl),decide_eq_true (all false rfl)⟩
  | strict =>
    constructor
    · intro ok s included
      cases s
      · cases included
      · exact of_decide_eq_true ok
    · intro all; exact decide_eq_true (all true rfl)
  | sloppy =>
    constructor
    · intro ok s included
      cases s
      · exact of_decide_eq_true ok
      · cases included
    · intro all; exact decide_eq_true (all false rfl)

end JsProof.Test262.ArrowEnvironment
