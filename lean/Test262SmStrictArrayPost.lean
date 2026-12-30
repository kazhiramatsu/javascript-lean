import Test262SmStrictArrayRun

/-!
Check the throw site, partial writes, per-index attributes, holes and exact length descriptor against the actual execution heap. Extending an array updates its length immediately. The ordinary borrowed receiver still has its original length at a failed deletion or write.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictArray
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open SmStrictBehavior (Row Request)
open Assign (lengthKey indexKey)


-- These independent predictions are assertions, never implementations of a method.
def image (q : Invocation) : Cells :=
  let xs := q.seed.cells
  match q.method,q.seed.lock,xs with
  | .unshift,.readOnly,_ => xs.take q.args.length ++ xs
  | .unshift,.fixed,_ => xs ++ xs.reverse.take 1
  | .reverse,.fixed,[a,b,c,d] => [d,b,c,a]
  | .shift,.fixed,_::b::tail | .splice,.fixed,_::b::tail => b::b::tail
  | _,_,_ => xs

def lengthField (q : Invocation) : Descriptor :=
  if q.seed.array then .data (num (image q).length) true false false
  else .fresh (num q.seed.cells.length)

def entry (s : Seed) (i : Nat) : Option Nat → Option Descriptor
  | none => none
  | some x => some (if i == s.atIndex then
      match s.lock with
      | .readOnly => .data (num x) false true true
      | .fixed => .data (num x) true true false
    else .fresh (num x))

def present : Cells → Nat
  | [] => 0
  | some _::xs => present xs + 1
  | none::xs => present xs

def checks (s : Seed) (o : Object) : Nat → Cells → Bool
  | _,[] => true
  | i,x::xs => decide (o.own (indexKey i) = entry s i x) && checks s o (i+1) xs

inductive CellsAt (s : Seed) (o : Object) : Nat → Cells → Prop where
  | nil : CellsAt s o i []
  | step : o.own (indexKey i) = entry s i x → CellsAt s o (i+1) xs → CellsAt s o i (x::xs)

theorem cells_iff {s o i xs} : checks s o i xs = true ↔ CellsAt s o i xs := by
  induction xs generalizing i with
  | nil => exact ⟨fun _ => .nil,fun _ => rfl⟩
  | cons x xs ih =>
    rw [checks,Bool.and_eq_true_iff,ih]
    constructor
    · exact fun r => .step (of_decide_eq_true r.1) r.2
    · intro r
      cases r with
      | step a b => exact ⟨decide_eq_true a,b⟩

def lookupCell : Cells → Nat → Option (Option Nat)
  | [],_ => none
  | a::_,0 => some a
  | _::xs,j+1 => lookupCell xs j

theorem CellsAt.atIndex (proof : CellsAt s o i xs) {j x} (hit : lookupCell xs j = some x) :
    o.own (indexKey (i+j)) = entry s (i+j) x := by
  induction proof generalizing j with
  | nil => cases hit
  | @step i a rest present _ ih =>
    cases j with
    | zero =>
      have eq : a = x := Option.some.inj hit
      exact eq ▸ present
    | succ j =>
      rw [← Nat.add_assoc,Nat.add_right_comm]
      exact ih hit

def rejected (q : Invocation) : MaybeError :=
  some (q.seed.lock,source,indexKey q.seed.atIndex)

def observed (q : Invocation) (h : Memory) : Bool :=
  match h.node source with
  | none => false
  | some o => decide (h.extra = rejected q) &&
      decide (o.own lengthKey = lengthField q) &&
      decide (o.properties.length = present (image q) + 1) && checks q.seed o 0 (image q)

def Captured (q : Invocation) (h : Memory) :=
  ∃ o, h.node source = some o ∧ h.extra = rejected q ∧
    o.own lengthKey = lengthField q ∧ o.properties.length = present (image q) + 1 ∧
    CellsAt q.seed o 0 (image q)

theorem captured_iff {q h} : observed q h = true ↔ Captured q h := by
  unfold observed Captured
  cases h.node source with
  | none =>
    constructor
    · intro bad;cases bad
    · rintro ⟨_,bad,_⟩;cases bad
  | some o =>
    change (_ && _ && _ && _) = true ↔ _
    rw [Bool.and_eq_true_iff,Bool.and_eq_true_iff,Bool.and_eq_true_iff,cells_iff]
    constructor
    · rintro ⟨⟨⟨a,b⟩,c⟩,d⟩
      exact ⟨_,rfl,of_decide_eq_true a,of_decide_eq_true b,of_decide_eq_true c,d⟩
    · rintro ⟨_,eq,a,b,c,d⟩
      cases eq
      exact ⟨⟨⟨decide_eq_true a,decide_eq_true b⟩,decide_eq_true c⟩,d⟩

end JsProof.Test262.SmStrictArray
