import Test262IntlCollatorEqualRead
import Test262Reflexivity
import Test262Source

/-!
Check all pairs, in written order. Canonical equality uses NFD and no
locale-specific equivalence table. Message arguments must also complete.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCollatorEqual
open Values Objects


open Intl.CollatorEqual

def acceptable (p : WordsPair) := distinct p.1 p.2 &&
  supported p.1 && supported p.2 && Strings.allowed (message p.1 p.2)

def verify (p : Program) := !p.isEmpty && p.all acceptable

namespace Split
def done (xs : Program) := xs.all acceptable = true
theorem nil : done [] := rfl
theorem cons (p : WordsPair) (xs : Program)
    (head : acceptable p = true) (tail : done xs) : done (p::xs) :=
  (Bool.and_eq_true _ _).mpr ⟨head,tail⟩
theorem finish (xs : Program) (nonempty : xs.isEmpty = false) (all : done xs) :
    verify xs = true := by
  rw [verify,Bool.and_eq_true,Bool.not_eq_true']
  exact ⟨nonempty,all⟩
end Split

structure Compared (a b : Text) : Prop where
  equality : Equal a b
  left : Display a
  right : Display b
  arguments : Strings.allowed (message a b) = true

theorem successful {a b} (yes : acceptable (a,b) = true) : Compared a b := by
  rw [acceptable,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at yes
  obtain ⟨⟨⟨eq,x⟩,y⟩,ok⟩ := yes
  exact ⟨compared (display x).input (display y).input eq,display x,display y,ok⟩

inductive Loop : Nat → Program → Nat → Prop where
  | endHere : Loop i [] i
  | more : Compared x y → Loop (i+1) rest n → Loop i ((x,y)::rest) n

structure Passed (p : Program) : Prop where
  nonempty : p.isEmpty = false
  bound : Intl.CollatorSort.Cached
  loop : Loop 0 p p.length

theorem replay {p : Program} (yes : p.all acceptable = true) (i : Nat) :
    Loop i p (i+p.length) := by
  induction p generalizing i with
  | nil => exact .endHere
  | cons q ps ih =>
    obtain ⟨x,y⟩ := q
    rw [List.all_cons,Bool.and_eq_true] at yes
    rw [List.length_cons,Nat.add_comm ps.length 1,← Nat.add_assoc]
    exact .more (successful yes.1) (ih yes.2 (i+1))

theorem verified {p} (yes : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,Bool.not_eq_true'] at yes
  have run := replay yes.2 0
  rw [Nat.zero_add] at run
  exact ⟨yes.1,Intl.CollatorSort.cached,run⟩


def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (done : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨_,_,lexedWith lexAll bind comment lex mode,read,verified done⟩
end JsProof.Test262.IntlCollatorEqual
