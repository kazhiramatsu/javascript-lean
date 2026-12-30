import Test262ClassPoisonSequence
import Test262ArgumentProbeSlots

/-!
A FunctionExpression inside ClassHeritage is strict under §11.2.2. The default derived constructor forwards the actual argument list directly. The common SuperCall prefix models an abrupt base construction before any binding or derived initialization.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassPoison
open JsProof.Objects
open GeneratorMeta (V key str num flag ascii)
open FunctionAccess (Log Layout property parent poison invoke)
open FunctionNew (Store deny)
open TargetSuper (proto constructor fresh origin)

namespace Heritage

def ordinary := GeneratorMeta.fn 1 "" 0 [GeneratorMeta.link 6 true]
def made (a : Layout) :=
  (((begin a).allocate (proto (some 0) 7)).2.allocate ordinary).2
def ready (a : Layout) := fresh ⟨7,some 6⟩ "D" 0 (made a)
def initial (a : Layout) := view (ready a) []
def logged (a : Layout) := view (ready a) (readLog a false .arguments [])
def born (a : Layout) := ((logged a).allocate (FunctionNew.Base.fresh 0 (.object 8))).2

theorem access (a : Layout) :
    TargetSuper.extendsFrom (made a) 7 6 ∧
    (ready a).node 9 = some (constructor "D" 0 7 8) ∧
    (constructor "D" 0 7 8).prototype = some 7 ∧
    (initial a).node 7 = some ordinary ∧
    ordinary.own (property .arguments) = none ∧
    Get invoke (initial a) 7 (property .arguments) (.object 7) 2
      (.typeError,logged a) :=
  ⟨TargetSuper.heritage rfl,rfl,rfl,rfl,rfl,⟨_,
    .parent rfl rfl rfl (.own rfl (FunctionAccess.inherited _ _).1),.getter⟩⟩

def callee (strict : Bool) (xs : List V) :=
  ArgumentProbes.read (ArgumentProbes.activation strict xs) ArgumentProbes.arg
    ArgumentScripts.calleeKey

def body (strict : Bool) (xs : List V) : FunctionNew.Base.Body Log := fun _ h => do
  let (out,_) ← callee strict xs
  pure (out.map (fun _ => .undef),h)

theorem strict_body (xs : List V) (self : ObjectId) (h : FunctionAccess.Store) :
    body true xs self h = some (.typeError,h) ∧
    body false xs self h = some (.normal .undef,h) := by
  unfold body callee
  rw [ArgumentProbes.callee_strict,ArgumentProbes.callee_sloppy]
  exact ⟨rfl,rfl⟩

theorem stopped (a : Layout) :
    FunctionNew.Base.Constructed invoke (body true []) 0 9 1 (logged a) (.typeError,born a) ∧
      (born a).node 10 = some (FunctionNew.Base.fresh 0 (.object 8)) ∧
      (born a).extra = (logged a).extra := by
  refine ⟨?_,rfl,rfl⟩
  apply FunctionNew.Base.construct_iff.mp
  rfl

theorem outside (a : Layout) :
    FunctionNew.Base.Constructed invoke (body false []) 0 9 1 (logged a)
      (.normal (.object 10),born a) :=
  FunctionNew.Base.construct_iff.mp rfl

inductive Fault where
  | typeError | invalid

def invokeBase (h : FunctionAccess.Store) (base : ObjectId) (xs : List V)
    (target : ObjectId) : SuperCall.Reply FunctionAccess.Store Fault V :=
  if base = 7 then
    match FunctionNew.Base.construct invoke (body true xs) 0 target 1 h with
    | some (.typeError,t) => (.error .typeError,t)
    | some (.normal v,t) => (.ok v,t)
    | _ => (.error .invalid,h)
  else (.error .invalid,h)

def ops : SuperCall.Ops FunctionAccess.Store Fault ObjectId (List V) V where
  lookup h :=
    match h.node 9 with
    | some {prototype := some p,..} => (.ok p,h)
    | _ => (.error .invalid,h)
  arguments h := (.ok [],h)
  constructor id := decide (id = 7)
  typeError := .typeError
  construct := invokeBase
  bindThis h _ := (.ok (),h)
  elements h _ := (.ok (),h)

theorem interrupted (a : Layout) :
    SuperCall.Evaluates ops 9 (logged a) (.stopped .construct .typeError,born a) := by
  exact .construct (fn := 7) (t := logged a) (u := logged a) (args := [])
    rfl rfl rfl rfl

structure Observed (a : Layout) : Prop where
  base : TargetSuper.extendsFrom (made a) 7 6
  parent : (ready a).node 9 = some (constructor "D" 0 7 8)
  first : Get invoke (initial a) 7 (property .arguments) (.object 7) 2 (.typeError,logged a)
  activation : callee true [] = some (.typeError,ArgumentProbes.activation true [])
  second : FunctionNew.Base.Constructed invoke (body true []) 0 9 1 (logged a) (.typeError,born a)
  failure : SuperCall.Evaluates ops 9 (logged a) (.stopped .construct .typeError,born a)
  retained : (born a).extra = readLog a false .arguments []

theorem observed (a : Layout) : Observed a :=
  ⟨(access _).1,(access _).2.1,(access _).2.2.2.2.2,
    ArgumentProbes.callee_strict [],(stopped _).1,interrupted _,rfl⟩

end Heritage

end JsProof.Test262.ClassPoison
