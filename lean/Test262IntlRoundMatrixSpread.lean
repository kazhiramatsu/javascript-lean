import Test262IntlRoundMatrixSyntax
import ObjectCopyData

/-!
Copy the enumerable own properties of a literal before adding the priority.
The source's userGrouping key is an ordinary property with no option meaning.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlRoundMatrix
open Values Objects


open Objects.Intl
open IntlDecimalRound (Bag Atom Cases Suite entries)
open Options (field ascii)
open Digits.Access (literal peek put)

def opt (m : Mode) : Bag := [("roundingPriority",.word m.label),("userGrouping",.disabled)]

def origin (xs : Bag) := literal (entries xs)
def before (xs : Bag) : Heap Unit :=
  ⟨[{},origin xs,literal []],()⟩
def after (xs : Bag) : Heap Unit :=
  ⟨[{},origin xs,origin xs],()⟩
def calls : Objects.Calls Unit := fun _ _ _ h => (.typeError,h)

def copied (kv : String × IntlDecimalRound.Atom) : List Assign.Event :=
  let k := field kv.1
  let v := kv.2.value
  [.own 1 k (.normal (some (.fresh v))),.read 1 k (.normal v),.write 2 k v (.normal true)]

def trace (xs : Bag) : Assign.Trace Unit Unit :=
  ⟨.normal (),after xs,.keys 1 (.normal (xs.map fun kv => field kv.1)) :: xs.flatMap copied⟩

def permits (kv : String × IntlDecimalRound.Atom) : Bool :=
  decide (kv.1 = "minimumFractionDigits" ∨ kv.1 = "maximumFractionDigits" ∨
    kv.1 = "minimumSignificantDigits" ∨ kv.1 = "maximumSignificantDigits")

def spreads (xs : Bag) :=
  xs.all permits &&
    decide (Copy.run (Assign.ordinary calls) (before xs) 2 (.object 1) [] = some (trace xs)) &&
    decide (peek (origin xs) "useGrouping" = .undef)

def result (xs : Bag) (m : Mode) :=
  put (put (origin xs) ("roundingPriority",(.primitive (.text m.label))))
    ("userGrouping",.primitive (.flag false))

structure Spread (xs : Bag) : Prop where
  fields : ∀ kv ∈ xs, permits kv = true
  copied : Copy.Copies (Assign.ordinary calls) (before xs) 2 (.object 1) [] (trace xs)
  written : ∀ m, origin (xs ++ opt m) = result xs m
  ignored : ∀ m, peek (result xs m) "userGrouping" = .primitive (.flag false) ∧
    peek (result xs m) "useGrouping" = .undef ∧
    peek (result xs m) "roundingPriority" = (.primitive (.text m.label))

theorem spread {xs : Bag} (ok : spreads xs = true) : Spread xs := by
  rw [spreads,Bool.and_eq_true,Bool.and_eq_true,Values.checked_all,decide_eq_true_eq,
    decide_eq_true_eq] at ok
  refine ⟨ok.1.1,Copy.copies_iff.mp ok.1.2,?_,?_⟩
  · intro m
    unfold origin literal entries
    have concatenate (a b : Digits.Access.Entries) (o : Object) :
        (a ++ b).foldl put o = b.foldl put (a.foldl put o) := by
      induction a generalizing o with
      | nil => rfl
      | cons kv rest ih => exact ih (put o kv)
    rw [List.map_append,concatenate]
    rfl
  · intro m
    unfold result put peek
    rw [Object.own_put,
      Object.own_put_other _ (show field "useGrouping" ≠ field "userGrouping" by decide),
      Object.own_put_other _ (show field "useGrouping" ≠ field "roundingPriority" by decide),
      Object.own_put_other _ (show field "roundingPriority" ≠ field "userGrouping" by decide),
      Object.own_put]
    exact ⟨rfl,ok.2,rfl⟩

end JsProof.Test262.IntlRoundMatrix
