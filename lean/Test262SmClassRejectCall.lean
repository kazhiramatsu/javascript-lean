import Test262SmClassRejectRead
import Test262SmSuperSpreadCtor

/-!
The harness invokes the actual class constructor or the function directly. An unbound call has no NewTarget even when this was converted to the global object.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassReject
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

open Objects.Iteration

open Objects.CallSequence (dispatch Dispatched)

-- Default constructors are built-in functions. Step 14.a.ii runs
-- before the branch between base and derived construction.
def defaultEntry (n : Option Nat) (h : Store) : Option (Outcome Unit V) :=
  match n with
  | none => some (.typeError,h)
  | some _ => none

def onDefault (fn : Nat) : Invocation.Operations Unit where
  realm := ⟨0,fun _ => none,fun s _ _ => s⟩
  get := fun _ _ _ _ => none
  callable _ f := decide (f = fn)
  call h _ _ _ := defaultEntry none h

def callee (v : V) : CallSequence.Action Unit CallSequence.Target :=
  fun h => some (.normal ⟨v,.undef⟩,h)

structure Called (fn : Nat) (h : Store) : Prop where
  callable : (onDefault fn).callable h fn = true
  entry : defaultEntry none h = some (.typeError,h)
  dispatch : Dispatched (onDefault fn) h (callee (.object fn)) [] (.typeError,h)
  notNew : ∀ n, defaultEntry (some n) h = none

theorem called (fn : Nat) (h : Store) : Called fn h := by
  have yes : (onDefault fn).callable h fn = true := decide_eq_true rfl
  exact ⟨yes,rfl,.normal rfl (.normal rfl (.called yes rfl)),fun _ => rfl⟩

def first (name : String) := SmSuperSpread.install FunctionNew.start name 0
def anonymous (name : String) := SmSuperSpread.install (first name) "" 0
def second (x y : String) := TargetSuper.fresh ⟨7,some 6⟩ y 0 (anonymous x)

structure ClassesCalled (x y : String) : Prop where
  created : (first x).node 5 = some (TargetSuper.constructor x 0 1 4)
  base : Called 5 (first x)
  parent : (anonymous x).node 7 = some (TargetSuper.constructor "" 0 1 6)
  extendsAnon : TargetSuper.extendsFrom (anonymous x) 7 6
  derived : (second x y).node 9 = some (TargetSuper.constructor y 0 7 8)
  child : Called 9 (second x y)

theorem classes (x y : String) : ClassesCalled x y :=
  ⟨rfl,called ..,rfl,TargetSuper.heritage rfl,rfl,called ..⟩

def root := (FunctionNew.start.allocate {prototype:=some 0}).2
def prepared (x : String) := (FunctionNew.ordinary root x 0).2
def frame (strict : Bool) := CallTarget.call CallTarget.global strict 6 .absent []

def invocation (strict : Bool) : CallSequence.Action Unit CallSequence.Target := fun h => do
  let nt ← CallTarget.getNewTarget [some (frame strict)]
  callee nt h

structure WithoutNew (strict : Bool) (name : String) : Prop where
  created : (prepared name).node 6 = some (FunctionNew.ordinaryFunction name 0 5)
  receiver : (frame strict).receiver = some (if strict then .undef else .object CallTarget.global)
  target : CallTarget.getNewTarget [some (frame strict)] = some .undef
  dispatch : ∀ ops, Dispatched ops (prepared name) (invocation strict) [] (.typeError,prepared name)

theorem thunk (strict name) : WithoutNew strict name := by
  refine ⟨rfl,rfl,rfl,fun ops => ?_⟩
  exact .normal (x:=⟨.undef,.undef⟩) rfl (.normal (x:=[]) rfl (.invalid (fun _ eq => nomatch eq)))

theorem contrast (n : Nat) :
    CallTarget.getNewTarget [some (CallTarget.enter 6 n [] none)] = some (.object n) :=
  CallTarget.entered ..

end JsProof.Test262.SmClassReject
