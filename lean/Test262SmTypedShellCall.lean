import Test262SmTypedShellRealm

/-!
Direct calls, Function.prototype.call, Function.prototype.apply and Reflect.apply. Shared constructor wrappers are ECMAScript classes. For an omitted new.target, dispatch on a concrete typed constructor and entry to the shared wrapper class both fail before any body effect.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedShell
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open Assign (lengthKey indexKey)

open FunctionNew (Store deny)

open SmSuperSpread (cls number)
open SmClassEnvironments (throws)

open SmIntrinsicError (Checked Ready next)
open Values (Number Datum)
open TypedArrayStates (target targetId bufferId)
open TypedArraySetup (Request)
open TypedArrays (Capacity)
open TypedArrayFamily (projection address)
open TypedArrayStates (Layout callbackId)
open TypedArrays (Element)
open SmTypedLoop (Visits)
open Objects.Iteration
open TryCatch (World)


open FunctionDispatch (Invoke)
open SmClassDirect (Continuation)

-- In every admitted call the arguments are either [] or one Number.
def actual : List V → Option TypedArrays.Entry.First
  | [] => some .omitted
  | [.primitive (.number x)] => some (.number x)
  | _ => none

def noNew (h : Store) (a : TypedArrays.Entry.First) : Option (Outcome Unit V) :=
  match TypedArrays.Entry.gate none a with
  | .error .typeError => some (.typeError,h)
  | _ => none

def dispatch (c : Ctor) (body : Continuation) : Invoke Unit := fun h i receiver args =>
  if c.shared then Invocation.apply (SmClassDirect.classOps 10 body) h receiver args (.object i)
  else (actual args).bind (noNew h)

def callable (_ : Store) (i : Nat) := decide (i = 10)
def empty : ArraySearch.Ops Unit where
  box _ _ := none
  get h i k := Objects.get deny h i k (.object i) h.nodes.length
  has _ _ _ := none
  convert h x := match x with
    | .primitive (.number v) => some (.normal (ArraySearch.truncate v),h)
    | _ => none

abbrev nilValue := Value.primitive .null
def receiver := Value.object 10
def array := Value.object 8
def raw := FunctionDispatch.Effects.provide empty 1

theorem stopped {args a} (c : Ctor) (body : Continuation) (v : V)
    (input : actual args = some a) :
    dispatch c body (realm c) 10 v args = some (.typeError,realm c) := by
  unfold dispatch
  split
  · exact (SmClassDirect.blocked _ _ _ _ _).2.2.1
  · rw [input];rfl

structure Routes (c : Ctor) (body : Continuation) (arg : Nat) : Prop where
  bare : dispatch c body (realm c) 10 .undef [] = some (.typeError,realm c)
  number : dispatch c body (realm c) 10 .undef [num arg] = some (.typeError,realm c)
  viaCall : Get deny (realm c) 10 (key "call") receiver 3 (.normal (.object 4),realm c)
  viaApply : Get deny (realm c) 10 (key "apply") receiver 3 (.normal (.object 5),realm c)
  viaReflect : Get deny (realm c) 7 (key "apply") (.object 7) 1 (.normal (.object 6),realm c)
  length : Get deny (realm c) 8 lengthKey array 1 (.normal (num 0),realm c)
  collected : FunctionDispatch.Effects.Collected empty (realm c) 8 1 [] (realm c)
  call : FunctionDispatch.run callable raw (dispatch c body) (realm c) nilValue
    (.call []) receiver = some (.typeError,realm c)
  apply : ∀ route, FunctionDispatch.Effects.applyWith route callable empty 1 (dispatch c body)
    (realm c) receiver nilValue array = some (.typeError,realm c)
  target : CallTarget.getNewTarget [some (SmClassDirect.prepare 10 [])] = some .undef

theorem routes (c : Ctor) (body : Continuation) (arg : Nat) : Routes c body arg := by
  have denied := stopped (args:=[]) (a:=.omitted) c body nilValue rfl
  have read : FunctionDispatch.Effects.Collected empty (realm c) 8 1 [] (realm c) :=
    FunctionDispatch.Effects.collected_iff.mp rfl
  have enabled : callable (realm c) 10 = true := rfl
  refine ⟨stopped (a:=.omitted) _ _ _ rfl,stopped (a:=.number (.ofNat arg)) _ _ _ rfl,
    get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl,read,
    (FunctionDispatch.callable enabled).mpr (.called (vs:=[]) (t:=realm c) rfl denied),?_,rfl⟩
  exact fun route => (read.call (m:=route) enabled).trans denied

-- Each host constructor can itself serve as a newTarget. Rejection in
-- this client is specific to [[Call]] without an actual new.target.
theorem as_constructor (c : Ctor) :
    TypedArrays.Entry.Enter (some (address .constructor c.element)) .omitted (.ok .empty) ∧
    (TypedArrayBrands.Node.concrete c.element).constructible = true ∧
    (SmClassDirect.enter false) = (fun k => k) := by
  exact ⟨.empty,rfl,rfl⟩

end JsProof.Test262.SmTypedShell
