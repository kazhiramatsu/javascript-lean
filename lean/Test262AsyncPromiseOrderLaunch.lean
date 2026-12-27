import Test262AsyncPromiseOrderSupply

/-!
A declaration list runs left to right before the first job. The
sequence literal is allocated once. A nested collect may install its
own element handlers while outer argument expressions are evaluated.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromiseOrder
open PromiseMethod (World)
open Async (bind_some)

def begin (eval : Eval α) : Eval (Origin α)
  | s,.simple v => leaf s v
  | s,.collect op xs => do
    let (values,t) ← arguments eval s xs
    collect t op values

def evaluate (eval : Eval α) : Eval (Term α) := fun s term => do
  let (v,t) ← begin eval s term.start
  chain t v term.links

def State.push (s : State) (n : Nat) : Option State := do
  let w ← s.world.append {} (.literal (.number (Values.Number.ofNat n)))
  return s.replace w

def State.init (s : State) (first : Option Nat) : Option State := do
  guard (!s.world.array)
  let t := s.replace {s.world with array := true}
  match first with
  | some n => t.push n
  | none => return t

def store (s : State) (v : Async.Value) (name : Option String) : Option State := do
  let .promise _ := v | none
  match name with
  | some x =>
    guard (PromiseMethod.lookup x s.world.globals).isNone
    return s.replace (s.world.bind x (.value v))
  | none => return s

def execute (s : State) : Statement → Option State
  | .init n => s.init n
  | .push n => s.push n
  | .eval name x => do
    let (result,t) ← evaluate (evaluate leaf) s x
    store t result name

def launch (s : State) : List Statement → Option State
  | [] => some s
  | st::rest => do launch (← execute s st) rest

def File.start (f : File) := launch {} f.statements

inductive ValuesOf (eval : Eval α) : State → List α → List Async.Value → State → Prop
  | nil {s} : ValuesOf eval s [] [] s
  | next {s t u x xs v vs} : eval s x = some (v,t) → ValuesOf eval t xs vs u →
      ValuesOf eval s (x::xs) (v::vs) u

theorem arguments_iff (eval : Eval α) (s : State) (xs : List α) (vs : List Async.Value)
    (t : State) : arguments eval s xs = some (vs,t) ↔ ValuesOf eval s xs vs t := by
  constructor
  · induction xs generalizing s vs with
    | nil => intro h; cases h; exact .nil
    | cons x xs ih =>
      intro ok
      rw [arguments] at ok
      obtain ⟨⟨v,u⟩,a,ok⟩ := bind_some ok
      obtain ⟨⟨vs',t'⟩,b,ok⟩ := bind_some ok
      cases ok
      exact .next a (ih _ _ b)
  · intro ok
    induction ok with
    | nil => rfl
    | next a _ ih => simp [arguments,a,ih]

theorem collection_iff {eval : Eval α} {s t : State} {op : AsyncPromiseIter.Op}
    {xs : List α} {v : Async.Value} :
    begin eval s (.collect op xs) = some (v,t) ↔
      ∃ vs u, ValuesOf eval s xs vs u ∧ collect u op vs = some (v,t) := by
  rw [begin]
  constructor
  · intro ok
    obtain ⟨⟨vs,u⟩,a,ok⟩ := bind_some ok
    exact ⟨vs,u,(arguments_iff _ _ _ _ _).mp a,ok⟩
  · rintro ⟨vs,u,a,b⟩
    rw [(arguments_iff _ _ _ _ _).mpr a]
    exact b

end JsProof.Test262.AsyncPromiseOrder
