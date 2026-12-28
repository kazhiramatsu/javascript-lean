import Test262FunctionReturnWorld

/-!
A failed call prevents the following assignment or direct eval. ResolveBinding searches the closure frame. Property call syntax performs ordinary [[Get]] on the new receiver. The distinction between a missing binding and a missing property survives the catch boundary.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.FunctionReturn
open Objects (Object ObjectId Heap Calls Outcome Descriptor Get Set)
open GeneratorMeta (V key num str flag ascii hidden link fn unpack repack)
open FunctionNew (ordinary base dataAt Form)
open Values (Text)

namespace Factory

open FunctionNew

inductive Route
  | assigned (n : Nat)
  | absent (n : Nat)
  | localCall (s : Text)
  | hidden (s : Text)
  | beforeEval (s : Text)
  | direct (s : Text)
  deriving Lean.ToExpr

def Route.member : Route → Bool
  | .assigned _ | .absent _ | .hidden _ => true
  | _ => false

def Route.answer : Route → V
  | .assigned n | .absent n => num n
  | .localCall s | .hidden s | .beforeEval s | .direct s => .primitive (.text s)

/-- Reserve distinct Error, ReferenceError, Test262Error prototypes.
Caught values are classified by the intrinsic brand, with ordinary
prototype traversal in the user-value case. -/
def realm :=
  let h := setup "FACTORY" 0
  let e := (h.allocate { prototype := some 0 }).2
  let r := (e.allocate { prototype := some 6 }).2
  (r.allocate { prototype := some 0 }).2

def receiver : World := (realm.allocate {prototype := some 4}).2
def first (h : World) := dataAt h 9 "id" (num 0) true

abbrev Pending := Frame × World

def install (f : Frame) (h : World) (x : V) : Pending :=
  let (j,t) := declare h "func" ⟨.constant x,f.strict,f.localNames⟩
  (f.assign "func" (.object j),t)

/-- Strict direct eval uses a private declaration environment. A
non-strict direct eval declaration reaches the caller's variable
environment, given the admitted fresh name and no lexical conflicts. -/
def evaluate (f : Frame) (h : World) (x : V) : Pending :=
  let (g,t) := install f {h with extra := {h.extra with evalCount := h.extra.evalCount+1}} x
  (if f.strict then f else g,t)

def assignMethod (i : ObjectId) (f : Frame) (h : World) (x : V) : Option Pending := do
  let (j,t) := declare h "" ⟨.constant x,f.strict,f.localNames⟩
  pure (f,← putAt t i "func" (.object j))

def prepare (strict : Bool) (r : Route) (i : ObjectId) (h : World) : Option Pending := do
  let f := enter strict [] []
  let (f,t) := match r with
    | .localCall _ | .hidden _ => install f h r.answer
    | _ => (f,h)
  let a ← putAt t i "id" (num 0)
  match r with
  | .assigned _ => assignMethod i f a r.answer
  | .direct _ => pure (evaluate f a r.answer)
  | _ => pure (f,a)

def resolve (r : Route) (i : ObjectId) (f : Frame) (h : World) : Option (Outcome State V) := do
  let v ← if r.member then do pure (some (← readAt h i "func")) else pure (f.get "func")
  match v with
  | some (.object j) => pure (.normal (← invoke h j []),h)
  | some (.primitive .undef) => pure (.typeError,h)
  | none =>
    guard ((h.extra.globals.own (key "func")).isNone)
    let (e,t) := h.allocate {prototype := some 7}
    pure (.throwValue (.object e),t)
  | _ => none

def after (r : Route) (i : ObjectId) (f : Frame) (x : V) (h : World) :
    Option (Outcome State V) := do
  let t ← putAt h i "id" x
  let (_,u) ← match r with
    | .absent _ => assignMethod i f t r.answer
    | .beforeEval _ => some (evaluate f t r.answer)
    | _ => some (f,t)
  pure (.normal .undef,u)

def body (strict : Bool) (r : Route) : Base.Body State := fun i h => do
  let (f,t) ← prepare strict r i h
  let out ← resolve r i f t
  out.bind (after r i f)

def run (strict : Bool) (r : Route) := create realm (body strict r)

theorem declaration (f : Frame) (h : World) (x : V) :
    let (g,t) := install f h x
    ∃ j, g.get "func" = some (.object j) ∧ invoke t j [] = some x := by
  let c : Closure := ⟨.constant x,f.strict,f.localNames⟩
  exact ⟨_,local_first ..,direct (fresh_body h "func" c).1 (f := enter f.strict [] [] f.localNames) rfl⟩

theorem injected (f : Frame) (h : World) (x : V) (sloppy : f.strict = false) :
    let (g,t) := evaluate f h x
    (∃ j, g.get "func" = some (.object j) ∧ invoke t j [] = some x) ∧
    t.extra.evalCount = h.extra.evalCount+1 := by
  dsimp only [evaluate]
  rw [sloppy]
  exact ⟨declaration ..,rfl⟩

theorem isolated (f : Frame) (h : World) (x : V) (strict : f.strict = true) :
    (evaluate f h x).1 = f := by
  dsimp only [evaluate]
  rw [strict]
  rfl

theorem called_first (strict r) :
    run strict r = body strict r 9 receiver >>= fun out => some (out.map (Base.result 9)) := rfl

theorem missing_member (strict n) :
    run strict (.absent n) = some (.typeError,first receiver) ∧
    readAt (first receiver) 9 "func" = some .undef ∧ readAt (first receiver) 9 "id" = some (num 0) :=
  ⟨rfl,rfl,rfl⟩

theorem local_not_member (strict s) :
    let (f,h) := install (enter strict [] []) receiver (.primitive (.text s))
    run strict (.hidden s) = some (.typeError,first h) ∧
    f.get "func" = some (.object 11) ∧ invoke h 11 [] = some (.primitive (.text s)) ∧
    readAt (first h) 9 "func" = some .undef ∧ readAt (first h) 9 "id" = some (num 0) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

def faulted (h : World) := (h.allocate {prototype := some 7}).2

theorem before_eval (strict s) :
    let h := faulted (first receiver)
    run strict (.beforeEval s) = some (.throwValue (.object 10),h) ∧
    Objects.Lineage.contains h 10 7 = some true ∧ Objects.Lineage.contains h 10 8 = some false ∧
    readAt h 9 "id" = some (num 0) ∧ h.extra.evalCount = 0 := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem strict_eval (s) :
    let (_,t) := evaluate (enter true [] []) (first receiver) (.primitive (.text s))
    let h := faulted t
    run true (.direct s) = some (.throwValue (.object 12),h) ∧
    Objects.Lineage.contains h 12 7 = some true ∧ readAt h 9 "id" = some (num 0) ∧
    h.extra.evalCount = 1 := ⟨rfl,rfl,rfl,rfl⟩

def completed (strict : Bool) (r : Route) : Option V := do
  let (.normal (.object i),h) ← run strict r | none
  readAt h i "id"

theorem obtained (strict n s) :
    completed strict (.assigned n) = some (num n) ∧
    completed strict (.localCall s) = some (.primitive (.text s)) ∧
    completed false (.direct s) = some (.primitive (.text s)) ∧ completed true (.direct s) = none :=
  ⟨rfl,rfl,rfl,rfl⟩

def caught (strict : Bool) (r : Route) : Option Bool := do
  match ← run strict r with
  | (.normal _,_) => pure false
  | (.typeError,_) => pure true
  | (.throwValue (.object ex),h) => pure (!(← Objects.Lineage.contains h ex 8))
  | _ => none

theorem caught_errors (strict n s) :
    caught strict (.absent n) = some true ∧ caught strict (.hidden s) = some true ∧
    caught strict (.beforeEval s) = some true := ⟨rfl,rfl,rfl⟩

end Factory

end JsProof.Test262.FunctionReturn
