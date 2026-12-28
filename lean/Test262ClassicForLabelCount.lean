import Test262ClassicForCost

/-!
A finite descending rank represents a counted for loop.
The fold supplies both a final completion and the exact number of
visits to the head. A separate proof connects it to the common loop
semantics including effects of nested statements.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ClassicForLabel
open ClassicFor (Loop Execution Trace Final Tick skip)
open ForOf (Exit Scalar)

/-- A client must prove that its chosen rank falls by one for every
continuing step. The body is allowed to mutate all other state. -/
structure Counter (S : Type) where
  init : S → S
  left : S → Nat
  body : S → Exit × S
  bump : S → S
  labels : List String

variable {S : Type}

def Counter.machine (c : Counter S) : Loop S where
  init s := (.ok (),c.init s)
  copy := skip
  test s := (.ok (.primitive (.flag (decide (0 < c.left s)))),s)
  body := c.body
  increment s := (.ok (),c.bump s)

def Falling (c : Counter S) :=
  ∀ s, 0 < c.left s → (c.body s).1.continues c.labels = true →
    c.left (c.bump (c.body s).2) + 1 = c.left s

structure Span (S : Type) where
  tests : Nat
  final : Final S

/-- The stop branch does not touch the increment. This total fold
is used to supply an inner statement to an outer loop. -/
def scan (c : Counter S) : Nat → Scalar → S → Span S
  | 0,v,s => ⟨1,⟨.test,.normal (some v),s⟩⟩
  | n+1,v,s =>
    let pair := c.body s
    if pair.1.continues c.labels then
      let more := scan c n (pair.1.carried v) (c.bump pair.2)
      ⟨more.tests+1,more.final⟩
    else ⟨1,⟨.body,pair.1.fill (some v),pair.2⟩⟩

def Counter.run (c : Counter S) (s : S) : Span S :=
  scan c (c.left (c.init s)) .undef (c.init s)

variable {c : Counter S} {s : S} {n : Nat}

theorem trace (fall : Falling c) (eq : c.left s = n) (v : Scalar) :
    Trace c.machine c.labels (scan c n v s).tests (.more v s) (scan c n v s).final := by
  induction n generalizing s v with
  | zero =>
    have negative : decide (0 < c.left s) = false := by rw [eq];rfl
    exact .next (.no rfl negative) .done
  | succ n ih =>
    have active : 0 < c.left s := by rw [eq]; exact Nat.succ_pos _
    have go := decide_eq_true active
    rw [scan]
    dsimp only
    cases h : (c.body s).1.continues c.labels with
    | false => exact .next (.stop rfl go (Prod.eta _).symm h) .done
    | true =>
      have lower := Nat.succ.inj ((fall s active h).trans eq)
      exact .next (.loop rfl go (Prod.eta _).symm h rfl rfl) (ih lower _)

theorem execution (fall : Falling c) (start : S) :
    Execution c.machine c.labels (c.run start).tests start (c.run start).final :=
  ⟨_,.ready rfl rfl,trace fall rfl _⟩

end JsProof.Test262.ClassicForLabel
