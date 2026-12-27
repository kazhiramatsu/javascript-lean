import Test262AsyncYieldIdentifierSpread
import Test262AsyncEdgeComplete

/-!
A request machine shared by synchronous and asynchronous clients. Its phases identify the syntactic yield whose result becomes the next argument. The asynchronous driver separately schedules awaits for each emitted value and explicit return.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncYieldIdentifier
open GeneratorMeta (Store)
open Async (Value)

def undef : Async.Value := .scalar .undef
def numeral (n : Nat) : Async.Value := .scalar (.number (.ofNat n))

inductive Body where
  | simple (n : Nat)
  | copies (p : Sources)

inductive Phase where
  | startArg | startObject | argument | nested | outer | localArg | last
  | completed | suspendedYield
  deriving DecidableEq

structure Cursor where
  phase : Phase
  heap : Store := ⟨[],()⟩
  count : Nat := 0

inductive Request where
  | absent
  | number (n : Nat)
  | source (id : Nat)

structure Reply where
  value : Async.Value
  done : Bool

def bare : Reply := ⟨undef,false⟩

def Body.initial : Body → Cursor
  | .simple _ => {phase := .startArg}
  | .copies p => {phase := .startObject,heap := p.store}

def Body.inputs : Body → List Request
  | .simple n => [.absent,.number n]
  | .copies _ => [.absent,.absent,.source 2,.source 3,.source 4]

def Body.final : Body → Cursor
  | .simple _ => {phase := .completed,count := 1}
  | .copies p => {phase := .suspendedYield,heap := p.store p.result p.second,count := 1}

def Body.outputs : Body → List Reply
  | .simple n => [bare,⟨numeral (n+1),true⟩]
  | .copies _ => [bare,bare,bare,bare,⟨.object 0,false⟩]

/-- An invocation creates the iterator before there is a first request.
The redundant first allocation in the spread script never enters its
body. Only start phases increment the enclosing callCount. -/
def pull (c : Cursor) (arg : Request) : Option (Cursor × Reply) := do
  match c.phase, arg with
  | .startArg, _ =>
    pure ({c with phase := .argument,count := c.count+1},bare)
  | .startObject, _ =>
    pure ({c with phase := .nested,count := c.count+1},bare)
  | .argument, .number n =>
    -- Small exact Number addition. The reader checks the argument bound.
    let localYield := n+1
    pure ({c with phase := .completed},⟨numeral localYield,true⟩)
  | .nested, .absent =>
    -- The second next delivers undefined to the inner yield of yield yield.
    pure ({c with phase := .outer},bare)
  | .outer, .source a =>
    let h ← spread c.heap 0 a
    pure ({c with phase := .localArg,heap := h},bare)
  | .localArg, .source b =>
    let h ← localCopy c.heap b
    pure ({c with phase := .last,heap := h},bare)
  | .last, .source d =>
    let h ← spread c.heap 0 d
    pure ({c with phase := .suspendedYield,heap := h},⟨.object 0,false⟩)
  | _, _ => none

def drive (c : Cursor) (acc : List Reply) : List Request → Option (Cursor × List Reply)
  | [] => some (c,acc)
  | a :: more => do
    let (d,r) ← pull c a
    drive d (acc ++ [r]) more

theorem drive_cons {c d : Cursor} {a : Request} {r : Reply}
    (h : pull c a = some (d,r)) (rs : List Reply) (more : List Request) :
    drive c rs (a :: more) = drive d (rs ++ [r]) more := by
  rw [drive,h]
  rfl

theorem returned (n : Nat) (first : Request) :
    drive (Body.simple n).initial [] [first,.number n] =
      some ((Body.simple n).final,(Body.simple n).outputs) := rfl

theorem spread_history (p : Sources) (first : Request) :
    drive (Body.copies p).initial [] [first,.absent,.source 2,.source 3,.source 4] =
      some ((Body.copies p).final,(Body.copies p).outputs) := by
  obtain ⟨h₁,_,_,h₄⟩ := exact_copies p
  have h₂ := (overrides p).1
  have step₂ : pull ⟨.outer,p.store,1⟩ (.source 2) =
      some (⟨.localArg,p.store p.first,1⟩,bare) := by
    unfold pull
    dsimp only
    rw [h₁]
    rfl
  have step₃ : pull ⟨.localArg,p.store p.first,1⟩ (.source 3) =
      some (⟨.last,p.store p.interim p.second,1⟩,bare) := by
    unfold pull
    dsimp only
    rw [h₂]
    rfl
  have step₄ : pull ⟨.last,p.store p.interim p.second,1⟩ (.source 4) =
      some ((Body.copies p).final,⟨.object 0,false⟩) := by
    unfold pull
    dsimp only
    rw [h₄]
    rfl
  have step₀ : pull (Body.copies p).initial first =
      some (⟨.nested,p.store,1⟩,bare) := rfl
  have step₁ : pull ⟨.nested,p.store,1⟩ .absent =
      some (⟨.outer,p.store,1⟩,bare) := rfl
  rw [drive_cons step₀,drive_cons step₁,drive_cons step₂,drive_cons step₃,drive_cons step₄]
  rfl

theorem complete (b : Body) : drive b.initial [] b.inputs = some (b.final,b.outputs) := by
  cases b with
  | simple n => exact returned n .absent
  | copies p => exact spread_history p .absent

end JsProof.Test262.AsyncYieldIdentifier
