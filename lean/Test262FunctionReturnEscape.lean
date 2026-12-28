import Test262FunctionReturnWorld

/-!
The returned object may itself be a callable function. Hoisting precedes the first write, while expressions and dynamic constructors run afterwards. Dynamic functions take their environment and intrinsic prototype from the function realm.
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

namespace Escape

open FunctionNew

inductive Maker
  | declaration
  | expression (suffix : Text)
  | dynamic
  deriving Lean.ToExpr

def Maker.before : Maker → Bool
  | .declaration => true
  | _ => false

def Maker.body (f : Frame) : Maker → Closure
  | .declaration => ⟨.step,f.strict,f.localNames⟩
  | .expression y => ⟨.append y,f.strict,f.localNames⟩
  | .dynamic => ⟨.step,false,[]⟩

def Maker.label : Maker → String
  | .dynamic => "anonymous"
  | _ => "__gunc"

def Maker.compiled : Maker → Nat
  | .dynamic => 1
  | _ => 0

def make (f : Frame) (k : Maker) (h : World) : Option (ObjectId × World) := do
  let t ← match k with
    | .dynamic => do
      -- Function.call(this, ...) uses %Function% as its own newTarget.
      let .object 1 ← readAt h 3 "prototype" | none
      pure {h with extra := {h.extra with builds := h.extra.builds + 1}}
    | _ => some h
  pure (declare t k.label (k.body f))

def body (strict : Bool) (k : Maker) (x y : V) : Base.Body State :=
  let f := enter strict ["arg1","arg2"] [x,y]
  Base.returned fun i h => do
    let (j,h) ← if k.before then do
        let (j,t) ← make f k h
        pure (j,← putAt t i "first" (← f.get "arg1"))
      else do
        let t ← putAt h i "first" (← f.get "arg1")
        make f k t
    let g := f.assign "__gunc" (.object j)
    let .object fnId ← g.get "__gunc" | none
    let h ← putAt h fnId "prop" (← g.get "arg2")
    pure (.returned (← g.get "__gunc"),h)

def built (strict : Bool) (k : Maker) (x y : V) :=
  let f := enter strict ["arg1","arg2"] [x,y]
  let h := dataAt (initial (setup "__func" 2)) 6 "first" x true
  let t := {h with extra := {h.extra with builds := k.compiled}}
  dataAt (declare t k.label (k.body f)).2 8 "prop" y true

theorem leaves_function (strict k x y) :
    let t := built strict k x y
    let f := enter strict ["arg1","arg2"] [x,y]
    Base.Constructed reject (body strict k x y) 0 5 1 (setup "__func" 2) (.normal (.object 8),t) ∧
    readAt t 6 "first" = some x ∧ readAt t 8 "first" = some .undef ∧ readAt t 8 "prop" = some y ∧
    bodyAt 8 t.extra.functions = some (k.body f) ∧
    t.extra.builds = k.compiled ∧ Objects.Lineage.contains t 8 1 = some true := by
  cases k <;> exact ⟨Base.construct_iff.mp rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def observe (strict : Bool) (k : Maker) (x y input : V) : Option (List V) := do
  let (.normal (.object i),t) ← create (setup "__func" 2) (body strict k x y) | none
  pure [← readAt t i "first",← readAt t i "prop",← invoke t i [input]]

theorem increment (strict x y) :
    observe strict .declaration x y (num 1) = some [.undef,y,num 2] ∧
    observe strict .dynamic x y (num 1) = some [.undef,y,num 2] := by
  constructor
  · let t := built strict .declaration x y
    have step : invoke t 8 [num 1] = some (num 2) :=
      direct (c := ⟨.step,strict,(enter strict ["arg1","arg2"] [x,y]).localNames⟩) rfl (inc ..)
    exact repack (Base.construct_iff.mpr (leaves_function strict .declaration x y).1)
      (repack (show readAt t 8 "first" = some .undef from rfl)
        (repack (show readAt t 8 "prop" = some y from rfl) (repack step rfl)))
  · let t := built strict .dynamic x y
    have step : invoke t 8 [num 1] = some (num 2) :=
      direct (c := ⟨.step,false,[]⟩) rfl (inc ..)
    exact repack (Base.construct_iff.mpr (leaves_function strict .dynamic x y).1)
      (repack (show readAt t 8 "first" = some .undef from rfl)
        (repack (show readAt t 8 "prop" = some y from rfl) (repack step rfl)))

theorem concatenation (strict x y s suffix) :
    observe strict (.expression suffix) x y (.primitive (.text s)) =
      some [.undef,y,.primitive (.text (s ++ suffix))] := rfl

end Escape

end JsProof.Test262.FunctionReturn
