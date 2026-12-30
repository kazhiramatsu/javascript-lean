import Test262AsyncSelfLog
import Test262HarnessSelfRead

/-!
Self-tests of the pinned Test262 helpers. checkSequence accepts a dense list of single-digit integers. Validate ordinary array reads against the literal, then compute the forEach prefix and comma join.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.HarnessCatch
open Objects
open Values (Number Text Datum)
open GeneratorMeta (V key num str flag ascii)
open TryCatch (World Action fetch write property)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)

open HarnessSelf (equal same_iff)
open ResourceStack (gate)

inductive Helper where
  | detach | missing | order | typed
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Call where
  | detach (hostMessage : Option Text)
  | order (before inside : List Nat)
  | typed
  deriving Repr, Lean.ToExpr

def Call.helper : Call → Helper
  | .detach (some _) => .detach
  | .detach none => .missing
  | .order .. => .order
  | .typed => .typed

structure Program where
  body : Call
  name : String
  message : Option Text
  deriving Repr, Lean.ToExpr

/-- The callback checks the current index before the next one. An index
belongs to the exceptional prefix just when this is the first mismatch. -/
def mismatch : List Nat → Nat → Option Nat
  | [],_ => none
  | x::xs,i => if x = i+1 then mismatch xs (i+1) else some i

inductive First : List Nat → Nat → Nat → Prop where
  | here (no : x ≠ i+1) : First (x::xs) i i
  | next (yes : First xs (i+1) j) : First ((i+1)::xs) i j

theorem first_iff : mismatch xs i = some j ↔ First xs i j := by
  constructor
  · induction xs generalizing i with
    | nil => intro eq;cases eq
    | cons x xs ih =>
      rw [mismatch]
      by_cases h : x = i+1
      · rw [ite_eq_left h,h]; exact fun ok => .next (ih ok)
      · rw [ite_eq_right h]; intro ok;cases ok;exact .here h
  · intro given
    induction given with
    | here h => rw [mismatch,ite_eq_right h]
    | next _ ih => rw [mismatch,ite_eq_left rfl,ih]

theorem consecutive : mismatch xs i = none ↔ xs = List.range' (i+1) xs.length := by
  induction xs generalizing i with
  | nil => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | cons x xs ih =>
    rw [mismatch,List.length_cons,List.range'_succ,List.cons.injEq]
    by_cases h : x = i+1
    · rw [ite_eq_left h,ih]; exact ⟨fun ok => ⟨h,ok⟩,And.right⟩
    · rw [ite_eq_right h]; exact ⟨(fun no => by cases no),fun ok => (h ok.1).elim⟩

def comma : List Nat → Text
  | [] => []
  | [x] => ascii x.repr
  | x::y::xs => ascii x.repr ++ 44 :: comma (y::xs)

def diagnostic (xs : List Nat) := ascii "Steps in unexpected sequence: '" ++ comma xs ++ [39]

def recorded (h : World) (id : ObjectId) : Nat → List Nat → Option Unit
  | _,[] => some ()
  | i,x::xs => do
    let (.normal v,_) ← Objects.get TryCatch.calls h id (Assign.indexKey i)
      (.object id) h.nodes.length | none
    guard (equal v (num x))
    recorded h id (i+1) xs

def array (xs : List Nat) (h : World) : Option World := do
  let (i,t) ← AsyncSelf.newArray (xs.map num) h
  guard (property t (.object i) "length" = some (num xs.length))
  recorded t i 0 xs
  pure t

def check (strict : Bool) (xs : List Nat) : Action := fun h => do
  let t ← array xs h
  match mismatch xs 0 with
  | none => pure (.normal (some (flag true)),t)
  | some _ => do
    let (e,u) ← AsyncSelf.failure strict (diagnostic xs) t
    pure (.thrown e,u)

theorem checked {strict xs h t} (ok : check strict xs h = some (.normal (some (flag true)),t)) :
    array xs h = some t ∧ xs = List.range' 1 xs.length := by
  obtain ⟨u,read,last⟩ := Assign.bind_some_iff.mp ok
  cases m : mismatch xs 0 with
  | none => rw [m] at last;cases last;exact ⟨read,consecutive.mp m⟩
  | some j =>
    rw [m] at last
    obtain ⟨⟨e,v⟩,_,absurd⟩ := Assign.bind_some_iff.mp last
    cases absurd

theorem unexpected {strict xs h e t} (ok : check strict xs h = some (.thrown e,t)) :
    ∃ u j, array xs h = some u ∧ First xs 0 j ∧
    AsyncSelf.failure strict (diagnostic xs) u = some (e,t) := by
  obtain ⟨u,read,last⟩ := Assign.bind_some_iff.mp ok
  cases m : mismatch xs 0 with
  | none => rw [m] at last;cases last
  | some j =>
    rw [m] at last
    obtain ⟨⟨x,v⟩,fail,out⟩ := Assign.bind_some_iff.mp last
    cases out
    exact ⟨u,j,read,first_iff.mp m,fail⟩

end JsProof.Test262.HarnessCatch
