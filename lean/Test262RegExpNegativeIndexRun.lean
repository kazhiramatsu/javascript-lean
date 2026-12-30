import Test262RegExpNegativeIndexMachine

/-! The dense input literal is fully evaluated before the first
iteration. The for-of projection reads the length before each next,
reads the live element in order, then reads length once more at done.
It assumes ordinary fresh arrays with the built-in values iterator. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
namespace JsProof.Test262.RegExpNegativeIndex
open Objects
open Values (Text Number)
open Objects.Compound.Power (Engine Inputs ExactAt)
open StringScripts (World State getter)
open RegExpInstanceStorage (Frame Active Created create first store stored)
open RegExpExecArguments (saw Saw)
open PrimitiveHome (key)
open RegExpExec (lastKey)

def numbers : List Offset → Option (List Number)
  | [] => some []
  | x :: xs => do
    let y ← x.eval
    return y :: (← numbers xs)

inductive Evaluated (engine : Engine) : List Offset → List Number → Prop where
  | nil : Evaluated engine [] []
  | cons : ValueAt engine x y → Evaluated engine xs ys → Evaluated engine (x :: xs) (y :: ys)

theorem values (ok : numbers xs = some ys) (eng : Exact engine) :
    Evaluated engine xs ys := by
  induction xs generalizing ys with
  | nil => cases ok; exact .nil
  | cons x xs ih =>
    obtain ⟨_,hit,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨_,more,done⟩ := Assign.bind_some_iff.mp rest
    cases done
    exact .cons (evaluated hit eng) (ih more)

def table (ns : List Number) :=
  Arrays.literal (some 1) (ns.map fun n => some (.primitive (.number n)))

def walk (p : Program) (a : Active) (i : ObjectId) :
    Nat → World → List Number → Option World
  | n,h,[] => if seen h i Assign.lengthKey (number n) then some h else none
  | n,h,x :: xs => do
    if seen h i Assign.lengthKey (number (n + (x :: xs).length)) &&
        seen h i (Assign.indexKey n) (.number x) then
      walk p a i (n+1) (← trial p a h x) xs
    else none

inductive Walk (p : Program) (a : Active) (i : ObjectId) :
    Nat → World → List Number → World → Prop where
  | nil : Saw h i Assign.lengthKey (number n) → Walk p a i n h [] h
  | cons : Saw h i Assign.lengthKey (number (n + (x :: xs).length)) →
      Saw h i (Assign.indexKey n) (.number x) → Trial p a h x t →
      Walk p a i (n+1) t xs u → Walk p a i n h (x :: xs) u

theorem walked (ok : walk p a i n h xs = some u) : Walk p a i n h xs u := by
  induction xs generalizing n h with
  | nil =>
    rw [walk] at ok
    split at ok
    next yes => cases ok; exact .nil (saw yes)
    next => cases ok
  | cons x xs ih =>
    rw [walk] at ok
    split at ok
    next good =>
      obtain ⟨len,entry⟩ := Bool.and_eq_true_iff.mp good
      obtain ⟨_,hit,rest⟩ := Assign.bind_some_iff.mp ok
      exact .cons (saw len) (saw entry) (tried hit) (ih rest)
    next => cases ok

def execute (p : Program) : Option World := do
  let f ← create first (.literal p.literal)
  let a ← f.current
  let ns ← numbers p.inputs
  let o ← table ns
  let (i,h) := f.heap.allocate o
  walk p a i 0 h ns

def check (p : Program) : Bool :=
  decide (operands p.inputs = [32,32,32,40]) && (execute p).isSome

def Replays (p : Program) (engine : Engine) :=
  ∃ f a ns o i h t, Created first (.literal p.literal) f ∧ f.current = some a ∧
    Evaluated engine p.inputs ns ∧
    table ns = some o ∧ (i,h) = f.heap.allocate o ∧ f.heap.node i = none ∧
    h.node i = some o ∧ Walk p a i 0 h ns t

def Verified (p : Program) :=
  operands p.inputs = [32,32,32,40] ∧
    ∀ engine, Exact engine → Replays p engine

theorem verified (ok : check p = true) : Verified p := by
  obtain ⟨calls,yes⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨of_decide_eq_true calls,?_⟩
  intro engine exactAt
  have hit : ∃ t, execute p = some t := by
    cases e : execute p with
    | none => rw [e] at yes; cases yes
    | some t => exact ⟨t,rfl⟩
  obtain ⟨_,done⟩ := hit
  obtain ⟨f,init,rest⟩ := Assign.bind_some_iff.mp done
  obtain ⟨a,active,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨ns,made,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨o,arr,rest⟩ := Assign.bind_some_iff.mp rest
  exact ⟨f,a,ns,o,_,_,_,RegExpInstanceStorage.created init,active,
    values made exactAt,arr,rfl,f.heap.allocate_fresh o,
    f.heap.node_allocate o,walked rest⟩

end JsProof.Test262.RegExpNegativeIndex
