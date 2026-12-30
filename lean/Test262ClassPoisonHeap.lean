import Test262TargetSuperClass
import Test262FunctionAccessLookup

/-!
Evaluating each empty object literal allocates a fresh right-hand side before the throwing setter runs. Construct the subclass only after both base writes.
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

def begin (a : Layout) : Store :=
  ⟨[{},parent a,FunctionAccess.thrower,FunctionAccess.thrower,
    FunctionAccess.thrower,FunctionAccess.thrower],()⟩

def root (a : Layout) := fresh origin "BaseClass" 0 (begin a)
def rhs : Object := {prototype := some 0}

inductive Point where
  | start | afterCaller | afterBoth
  deriving Repr

def Point.heap (h : Store) : Point → Store
  | .start => h
  | .afterCaller => (h.allocate rhs).2
  | .afterBoth => ((h.allocate rhs).2.allocate rhs).2

def parentDone (a : Layout) := Point.afterBoth.heap (root a)
def derived (a : Layout) := fresh ⟨7,some 6⟩ "SubClass" 0 (parentDone a)

def subject (child : Bool) := if child then 11 else 7
def first (child : Bool) := subject child + 1
def snapshot (a : Layout) (child : Bool) (step : Point) :=
  step.heap (if child then derived a else root a)

def view (h : Store) (log : Log) : FunctionAccess.Store := ⟨h.nodes,log⟩
def current (a : Layout) (child : Bool) (step : Point) (log : Log) :=
  view (snapshot a child step) log

def declaration (child : Bool) :=
  if child then constructor "SubClass" 0 7 10 else constructor "BaseClass" 0 1 6

theorem location (a : Layout) (child : Bool) (step : Point) (log : Log) :
    (current a child step log).node (subject child) = some (declaration child) ∧
    (current a child step log).node 7 = some (declaration false) ∧
    (current a child step log).node 1 = some (parent a) := by
  cases child <;> cases step <;> exact ⟨rfl,rfl,rfl⟩

theorem chains (a : Layout) :
    TargetSuper.extendsFrom (parentDone a) 7 6 ∧
    (derived a).node 10 = some (proto (some 6) 11) ∧
    (derived a).node 11 = some (declaration true) ∧
    (derived a).node 7 = some (declaration false) ∧
    (derived a).node 6 = some (proto (some 0) 7) :=
  ⟨TargetSuper.heritage rfl,rfl,rfl,rfl,rfl⟩

theorem missing (child : Bool) (k : FunctionAccess.Field) :
    (declaration child).own (property k) = none := by cases child <;> cases k <;> rfl

def depth (child : Bool) := if child then 3 else 2

theorem found (a : Layout) (child : Bool) (step : Point) (log : Log)
    (k : FunctionAccess.Field) :
    Search (current a child step log) (subject child) (property k) (depth child)
      (some ⟨1,poison a k⟩) := by
  obtain ⟨this,base,proto⟩ := location a child step log
  have final := Search.own (k := property k) (n := 0) proto
    (FunctionAccess.inherited a k).1
  cases child with
  | false => exact .parent base (missing false k) rfl final
  | true => exact .parent this (missing true k) rfl (.parent base (missing false k) rfl final)

def readLog (a : Layout) (child : Bool) (k : FunctionAccess.Field) (log : Log) : Log :=
  log ++ [((a.getter k).id,.object (subject child),[])]

def writeLog (a : Layout) (child : Bool) (k : FunctionAccess.Field)
    (id : ObjectId) (log : Log) : Log :=
  log ++ [((a.setter k).id,.object (subject child),[.object id])]

theorem get_restricted (a : Layout) (child : Bool) (step : Point) (log : Log)
    (k : FunctionAccess.Field) :
    Get invoke (current a child step log) (subject child) (property k) (.object (subject child))
      (depth child) (.typeError,current a child step (readLog a child k log)) :=
  ⟨_,found ..,.getter⟩

theorem set_restricted (a : Layout) (child : Bool) (step : Point) (log : Log)
    (k : FunctionAccess.Field) (id : ObjectId) :
    Set invoke (current a child step log) (subject child) (property k)
      (.object id) (.object (subject child)) (depth child)
      (.typeError,current a child step (writeLog a child k id log)) :=
  ⟨_,found ..,.setter⟩

end JsProof.Test262.ClassPoison
