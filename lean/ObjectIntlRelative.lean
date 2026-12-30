import ObjectIntl
import ObjectStringConversion

/-!
ECMA-402 (2026) §§18.3.3–4 and 18.5.1–2. The receiver guard
precedes conversion. Both conversions precede the finiteness test.
The normalization phase ends at the first use of locale-dependent
format data, or allocates and throws a fresh RangeError.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Relative
open Values (Text Number)

def names : List Text :=
  [[115,101,99,111,110,100],[109,105,110,117,116,101],[104,111,117,114],[100,97,121],
   [119,101,101,107],[109,111,110,116,104],[113,117,97,114,116,101,114],[121,101,97,114]]

def equivalent (word name : Text) := decide (word = name ∨ word = name ++ [115])

def lookup (word : Text) : List Text → Option Text
  | [] => none
  | name::rest => if equivalent word name then some name else lookup word rest

def singular (word : Text) := lookup word names

theorem recognized {word name : Text} {xs} (ok : lookup word xs = some name) :
    name ∈ xs ∧ (word = name ∨ word = name ++ [115]) := by
  induction xs with
  | nil => cases ok
  | cons x xs ih =>
    rw [lookup] at ok
    split at ok
    · cases ok
      exact ⟨.head _,of_decide_eq_true (by assumption)⟩
    · have h := ih ok
      exact ⟨.tail _ h.1,h.2⟩

theorem missed {word : Text} {xs} (bad : lookup word xs = none) :
    ∀ name ∈ xs, word ≠ name ∧ word ≠ name ++ [115] := by
  induction xs with
  | nil => intro name mem; cases mem
  | cons x xs ih =>
    rw [lookup] at bad
    split at bad
    · cases bad
    · next h =>
      intro name mem
      cases mem with
      | head =>
        exact ⟨fun e => h (decide_eq_true (Or.inl e)),fun e => h (decide_eq_true (Or.inr e))⟩
      | tail _ mem => exact ih bad _ mem

structure Arguments where
  number : Number
  unit : Text
  deriving DecidableEq, Repr, Lean.ToExpr

variable {S : Type}

def raise (proto : ObjectId) (h : Heap S) : Outcome S Arguments :=
  (.throwValue (.object h.nodes.length),(h.allocate { prototype := some proto }).2)

def finish (proto : ObjectId) (h : Heap S) (n : Number) (u : Text) : Outcome S Arguments :=
  if n.isFinite then
    match singular u with
    | none => raise proto h
    | some word => (.normal ⟨n,word⟩,h)
  else raise proto h

def normalize (ops : Strings.Ops S) (proto : ObjectId) (h : Heap S) (v u : Value) :
    Option (Outcome S Arguments) := do
  let a ← Strings.toNumber ops h v
  a.bind fun n t => do
    let b ← Strings.toText ops t u
    b.bind fun x k => some (finish proto k n x)

def run (ops : Strings.Ops S) (proto : ObjectId) (slots : Slots) (h : Heap S)
    (self v u : Value) :=
  enter slots "RelativeTimeFormat" self [v,u] h fun _ _ t => normalize ops proto t v u

theorem argument_entry {slots : Slots} {i : ObjectId} (branded : slots i "RelativeTimeFormat" = true)
    (ops : Strings.Ops S) (proto : ObjectId) (h : Heap S) (v u : Value) :
    run ops proto slots h (.object i) v u = normalize ops proto h v u :=
  accepts branded _

theorem wrong_brand {slots : Slots} {self} (bad : initialized slots "RelativeTimeFormat" self = false)
    (ops : Strings.Ops S) (proto : ObjectId) (h : Heap S) (v u : Value) :
    run ops proto slots h self v u = some (.typeError,h) :=
  reject bad _ _

end JsProof.Objects.Intl.Relative
