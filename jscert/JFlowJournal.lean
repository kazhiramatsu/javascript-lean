import JFlowControl

/-!
A finite sequence of local writes acts on both symbolic inputs and
runtime frames. A declaration hides subsequent writes to its own name.
On popping an empty block all remaining writes reach the surrounding scope.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.JSCert.FlowBridge.Journal
open JsProof.Flow JsProof.Test262 Comma Exponent ArithmeticTree Environment ReadFormula

open Frames Integers Bindings
abbrev Log := List (String × Int)
variable {m : Module} {s : World} {keys : List String} {f : InputsByName} {rights : Rights}
  {xs ys : Log} {key : String} {w : Bool} {v : Int}

def applyTo (f : InputsByName) : Log → InputsByName
  | [] => f
  | (x,i) :: rest => applyTo (put x i f) rest

def run (s : World) : Log → World
  | [] => s
  | (x,i) :: rest => run (changed s x i) rest

def hide (key : String) : Log → Log
  | [] => []
  | (x,i) :: rest => if x == key then hide key rest else (x,i) :: hide key rest

inductive Valid (keys : List String) : Log → Prop
  | nil : Valid keys []
  | cons {x : String} {i : Int} {rest : Log} :
    x ∈ keys → Valid keys rest → Valid keys ((x,i) :: rest)

theorem append : run s (xs ++ ys) = run (run s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons item rest ih => exact ih (s := changed s item.1 item.2)

theorem Valid.append (left : Valid keys xs) (right : Valid keys ys) : Valid keys (xs ++ ys) := by
  induction left with
  | nil => exact right
  | cons bound _ ih => exact .cons bound ih

theorem Valid.hide (all : Valid (key :: keys) xs) : Valid keys (Journal.hide key xs) := by
  induction all with
  | nil => exact .nil
  | @cons x i rest member _ ih =>
    rw [Journal.hide]
    split
    · exact ih
    · next distinct =>
      apply Valid.cons _ ih
      rcases List.mem_cons.mp member with rfl | hit
      · exact absurd (@decide_eq_true _ (String.decEq x x) rfl) distinct
      · exact hit

theorem restored (scope : Scope m s keys f rights) (valid : Valid keys xs) :
    Scope m (run s xs) keys (applyTo f xs) rights := by
  induction valid generalizing f s with
  | nil => exact scope
  | @cons x i rest bound _ ih => exact ih (s := changed s x i) (stored scope bound)

def pop (s : World) := {s with frames := s.frames.tail}

def enter (s : World) := {s with frames := [] :: s.frames}

theorem empty : pop (run (enter s) xs) = run s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons item rest ih => exact ih (s := changed s item.1 item.2)

theorem same {i : Int} : changed (Locals.extend s w key v) key i = Locals.extend s w key i := by
  have eq : (key == key) = true := @decide_eq_true _ (String.decEq key key) rfl
  unfold changed Locals.extend
  cases s.frames with
  | nil => rfl
  | cons frame rest =>
    dsimp only
    rw [Direct.update,List.find?_cons]
    dsimp only
    rw [eq]
    dsimp only
    rw [Direct.replace]
    dsimp only
    rw [eq]
    rfl

theorem other {x : String} {i : Int} (different : (x == key) = false) :
    changed (Locals.extend s w key v) x i = Locals.extend (changed s x i) w key v := by
  have miss : (key == x) = false := by
    cases hit : (key == x) with
    | false => rfl
    | true =>
      have eq := Direct.match_key hit
      subst key
      rw [hit] at different
      cases different
  unfold changed Locals.extend
  cases s.frames with
  | nil => rfl
  | cons frame rest =>
    dsimp only
    rw [Direct.update,Direct.update,List.find?_cons]
    dsimp only
    rw [miss]
    cases frame.find? (fun c => c.name == x) with
    | none => rfl
    | some cell =>
      dsimp only
      rw [Direct.replace]
      dsimp only
      rw [miss]
      rfl

theorem projection :
    pop (run (Locals.extend s w key v) xs) = pop (run s (hide key xs)) := by
  induction xs generalizing s v with
  | nil =>
    change pop (Locals.extend s w key v) = pop s
    unfold pop Locals.extend
    cases s.frames <;> rfl
  | cons item rest ih =>
    obtain ⟨x,i⟩ := item
    rw [run,hide]
    cases cmp : (x == key) with
    | true =>
      have eq := Direct.match_key cmp
      subst x
      rw [same]
      exact ih
    | false =>
      rw [other cmp]
      exact ih

end JsProof.JSCert.FlowBridge.Journal
