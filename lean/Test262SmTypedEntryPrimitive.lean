import Test262SmTypedShell
import ObjectTypedInputRun

/-!
ECMA-262 §§23.2.5.1 and 7.4.3. Allocate the view, GetMethod, call exactly once with the given object and no arguments. A primitive result stops before capturing next or allocating backing storage. The private trace identifies every call and receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedEntry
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

open SmTypedShell (Ctor Group roster)
open TypedArrays.ObjectInput (Constructs evaluate)
open TypedArrays.Static (End)


abbrev symbol := Symbols.Constant.iterator.id
def method : Object := GeneratorMeta.fn 1 "[Symbol.iterator]" 0
def arg : Object := {prototype:=some 0,properties:=[(.symbol symbol,.fresh (.object 15))]}
abbrev CallsMade := List (Nat × V × List V)

def initial (c : Ctor) : Heap CallsMade :=
  ⟨(SmTypedShell.realm c).nodes ++ [method,arg],[]⟩
def source : TypedArrays.ObjectInput.Request := ⟨10,16,symbol⟩
def enter (v : V) : Calls CallsMade := fun id receiver args h =>
  (.normal v,{h with extra:=(id,receiver,args)::h.extra})

def primitive (v : V) : TypedArrays.ObjectInput.Ops CallsMade where
  hooks := ⟨enter v,fun _ id => decide (id = 15)⟩
  length _ _ := none
  put _ _ _ _ := none
  attach _ _ := none

def fresh (c : Ctor) := ((initial c).allocate (ConstructorRealm.instanceObject 9)).2
def returned (c : Ctor) : Heap CallsMade := {fresh c with extra:=[(15,.object 16,[])]}
def invalid (c : Ctor) : End CallsMade := ⟨.openIt,.typeError,returned c⟩

structure Stopped (c : Ctor) (v : V) : Prop where
  target : TypedArrays.Entry.Enter (some 10) (.object 16) (.ok (.input 16))
  made : ConstructorRealm.Created (TypedArrays.ObjectInput.prototype (primitive v) (initial c)) 10 (initial c)
    (.normal 17,fresh c)
  read : Get (enter v) (fresh c) 16 (.symbol symbol) (.object 16) 1 (.normal (.object 15),fresh c)
  installed : (fresh c).node 15 = some method
  result : enter v 15 (.object 16) [] (fresh c) = (.normal v,returned c)
  invoked : Constructs (primitive v) c.element source (initial c) (invalid c)
  before : ∀ e, Constructs (primitive v) e source (initial c) (invalid c)

theorem stopped (c : Ctor) (x : V) (nonobject : ∀ id, x ≠ .object id) : Stopped c x := by
  have run : Constructs (primitive x) c.element source (initial c) (invalid c) := by
    refine TypedArrays.ObjectInput.evaluated (n:=3) ?_
    cases x with
    | primitive _ | symbol _ => rfl
    | object i => exact False.elim (nonobject i rfl)
  exact ⟨.object,ConstructorRealm.create_iff.mp rfl,get_iff.mpr rfl,rfl,rfl,run,
    run.before_allocation (fun _ _ => rfl)⟩

theorem uncaught_at_open {c x} (ok : Stopped c x) {other}
    (alt : Constructs (primitive x) c.element source (initial c) other) :
    other = invalid c ∧ other.heap.extra = [(15,.object 16,[])] := by
  cases alt.unique ok.invoked
  exact ⟨rfl,rfl⟩

inductive Atom where
  | plain (datum : Datum)
  | iterator
  deriving Lean.ToExpr

def Atom.value : Atom → V
  | .plain d => .primitive d
  | .iterator => .symbol symbol

theorem Atom.stopped (a : Atom) (c : Ctor) : Stopped c a.value := by
  apply SmTypedEntry.stopped
  cases a <;> intro i h <;> cases h

end JsProof.Test262.SmTypedEntry
