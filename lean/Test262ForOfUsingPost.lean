import Test262ForOfUsingIteration

/-!
Effects are quantified over all finite input lengths and values.
Repeated object identity does not collapse two captured addresses.
The sole read of the shadowed name in the right-hand array expression
occurs before GetIterator in the separate negative-access profile.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Using
open Lexical (Memory Closure Environment Slot Address)

def flat : List Visit → List (Async.Job Nat)
  | [] => []
  | v::vs => v.jobs ++ flat vs

def returns : List Visit → List Nat
  | [] => []
  | v::vs => v.resource :: returns vs

def delivered : Hint → Nat → List Nat → List (Async.Job Nat)
  | _,_,[] => []
  | kind,n,_::xs => reactions kind n ++ delivered kind (n+1) xs

theorem events_order (kind n xs) :
    returns (events kind n xs) = xs ∧
    flat (events kind n xs) = delivered kind n xs ∧
    (events kind n xs).length = xs.length := by
  induction xs generalizing n with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨a,b,c⟩ := ih (n+1)
    rw [events,returns,a,flat,b,delivered,List.length_cons,c]
    exact ⟨rfl,rfl,rfl⟩

theorem awaits (kind n xs) :
    (delivered kind n xs).length = if kind = .async then xs.length else 0 := by
  induction xs generalizing n with
  | nil => cases kind <;> rfl
  | cons x xs ih =>
    rw [delivered,List.length_append,ih]
    cases kind with
    | sync => rfl
    | async =>
      change 1+xs.length = xs.length + 1
      exact Nat.add_comm _ _

variable {kind : Hint} {old : Environment} {h t : Memory} {xs : List Nat}
  {fs : List Closure} {seen : List Visit}

theorem History.effects (run : History kind old h xs t fs seen) :
    returns seen = xs ∧ seen.length = xs.length ∧
    flat seen = delivered kind h.locals.length xs ∧
    (flat seen).length = if kind = .async then xs.length else 0 := by
  rw [(history_iff.mp run).2]
  obtain ⟨values,jobs,len⟩ := events_order kind h.locals.length xs
  exact ⟨values,len,jobs,(congrArg List.length jobs).trans (awaits ..)⟩

theorem History.result (run : History kind old h xs t fs seen) :
    t = ⟨h.outside,h.locals ++ (xs.map value).map (Lexical.localize true)⟩ ∧
    Lexical.invokeList t fs = Lexical.answers (xs.map value) := by
  have eq := (history_iff.mp run).1
  have a := Lexical.frames old true h (xs.map value)
  have b := Lexical.captured old true h (xs.map value)
  rw [← eq] at a b
  exact ⟨a,b⟩

theorem History.distinct (run : History kind old h xs t fs seen)
    {i j} (left : i < xs.length) (right : j < xs.length) (ne : i ≠ j) :
    Lexical.site fs i ≠ Lexical.site fs j := by
  have left' : i < (xs.map value).length := by rw [List.length_map]; exact left
  have right' : j < (xs.map value).length := by rw [List.length_map]; exact right
  have distinct := Lexical.distinct left' right' ne old true h
  rw [← (history_iff.mp run).1] at distinct
  exact distinct

def initial : Memory := ⟨.tdz,[]⟩

/-- The shadowed right-hand side tries to read x inside the temporary
head environment. It never yields an iterator or registers a resource. -/
def head (h : Memory) (old : Environment) : Option (Lexical.Answer × Memory × List Visit) := do
  let answer ← Lexical.load h (Lexical.temporary old true)
  pure (answer,h,[])

theorem head_failure (h old) : head h old = some (.referenceError,h,[]) := by
  rw [head,(Lexical.head_tdz h old).1]
  rfl

end JsProof.Test262.ForOf.Using
