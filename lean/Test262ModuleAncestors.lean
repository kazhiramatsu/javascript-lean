import Test262ModuleLink

/-!
ECMA-262 §16.2.1.6.1.3.3. Each work item is one notification from a
completed dependency. A parent can occur several times, once per
dependency. Only the last notification makes it runnable. Recursion
through synchronous bodies precedes the remaining siblings. The
execution order is a separate pass over the assigned async order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.ModuleAncestors

abbrev Names := List String

structure Graph where
  order : Names
  parents : String → Names
  hasAwait : String → Bool
  failed : String → Bool := fun _ => false

structure State where
  pending : String → Nat
  ready : Names := []

def State.skip (s : State) (g : Graph) (x : String) := s.ready.contains x || g.failed x

def State.set (s : State) (x : String) (n : Nat) : State :=
  {s with pending := fun y => if y = x then n else s.pending y}

def State.enable (s : State) (x : String) : State :=
  {s.set x 0 with ready := s.ready ++ [x]}

def Graph.spread (g : Graph) (x : String) (tail : Names) : Names :=
  if g.hasAwait x then tail else g.parents x ++ tail

def notify (g : Graph) (s : State) (x : String) (tail : Names) : Option (State × Names) :=
  if s.skip g x then some (s,tail)
  else if g.order.contains x = true then
    match s.pending x with
    | 0 => none
    | 1 => some (s.enable x,g.spread x tail)
    | n+2 => some (s.set x (n+1),tail)
  else none

inductive Notifies (g : Graph) (s : State) (x : String) (tail : Names) : State → Names → Prop where
  | ignore : s.skip g x = true → Notifies g s x tail s tail
  | wait : s.skip g x = false → g.order.contains x = true → s.pending x = n+2 →
      Notifies g s x tail (s.set x (n+1)) tail
  | last : s.skip g x = false → g.order.contains x = true → s.pending x = 1 →
      Notifies g s x tail (s.enable x) (g.spread x tail)

variable {g : Graph} {s t u : State} {x y : String} {todo tail rest : Names}

theorem notify_iff : notify g s x tail = some (t,rest) ↔ Notifies g s x tail t rest := by
  constructor
  · intro h
    cases skip : s.skip g x with
    | true =>
      rw [notify,ite_eq_left skip] at h
      cases h
      exact .ignore skip
    | false =>
      simp only [notify,skip,Bool.false_eq_true,ite_false] at h
      by_cases existsName : g.order.contains x = true
      · rw [ite_eq_left existsName] at h
        cases count : s.pending x with
        | zero => rw [count] at h; contradiction
        | succ n =>
          cases n with
          | zero => rw [count] at h; cases h; exact .last skip existsName count
          | succ n => rw [count] at h; cases h; exact .wait skip existsName count
      · rw [ite_eq_right existsName] at h; contradiction
  · intro h
    cases h with
    | ignore skip => rw [notify,ite_eq_left skip]
    | wait skip listed count | last skip listed count =>
      simp only [notify,skip,Bool.false_eq_true,ite_false,ite_eq_left listed,count]

def collect (g : Graph) : Nat → State → Names → Option State
  | _,s,[] => some s
  | 0,_,_ :: _ => none
  | n+1,s,x::xs => do
    let (t,rest) ← notify g s x xs
    collect g n t rest

inductive Gathers (g : Graph) : State → Names → State → Prop where
  | done {s : State} : Gathers g s [] s
  | next {s t u : State} {x : String} {tail rest : Names} : Notifies g s x tail t rest → Gathers g t rest u → Gathers g s (x::tail) u

theorem gathered {fuel} (ok : collect g fuel s todo = some t) : Gathers g s todo t := by
  induction fuel generalizing s todo with
  | zero =>
    cases todo with
    | nil => cases ok; exact .done
    | cons => cases ok
  | succ n ih =>
    cases todo with
    | nil => cases ok; exact .done
    | cons x xs =>
      cases step : notify g s x xs with
      | none => simp only [collect,step,Option.bind_eq_bind,Option.bind_none] at ok; contradiction
      | some p =>
        obtain ⟨v,more⟩ := p
        simp only [collect,step,Option.bind_eq_bind,Option.bind_some] at ok
        exact .next (notify_iff.mp step) (ih ok)

theorem Gathers.unique (one : Gathers g s todo t) (two : Gathers g s todo u) : t = u := by
  induction one generalizing u with
  | done => cases two; rfl
  | next a _ ih =>
    cases two with
    | next b h =>
      cases Option.some.inj ((notify_iff.mpr a).symm.trans (notify_iff.mpr b))
      exact ih h

end JsProof.Test262.ModuleAncestors
