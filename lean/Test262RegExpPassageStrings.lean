import Test262RegExpSweepInput
import ObjectRegExpPassageChain

/-! String concatenation is left associative even across replay
boundaries. The length check for the whole string supplies every
required intermediate bound. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpPassage
open Objects
open Values (Text)
open Objects.RegExpPassage (join)
open RegExpSweep (Input)
open StringScripts (World)

abbrev Words := List (List Text)

def terms : Words → List Text
  | [] => []
  | part::rest => part ++ terms rest

def blocks : Words → List Text
  | [] => []
  | part::rest => join part :: blocks rest

theorem join_append (a b : List Text) : join (a++b) = join a ++ join b := by
  induction a with
  | nil => rfl
  | cons t a ih => rw [List.cons_append,join,ih,join,List.append_assoc]

theorem same_input (xs : Words) : join (terms xs) = join (blocks xs) := by
  induction xs with
  | nil => rfl
  | cons t xs ih => rw [terms,join_append,ih];rfl

inductive Adds (h : World) : Text → List Text → Text → Prop
  | done : Adds h a [] a
  | next : Input.Evaluated h (.add a b) c → Adds h c bs s → Adds h a (b::bs) s

def Evaluated (h : World) (xs : Words) (s : Text) :=
  ∃ a bs, terms xs = a::bs ∧ Input.Evaluated h (.direct a) a ∧ Adds h a bs s

theorem allowed_left (ok : Strings.allowed (a++b) = true) : Strings.allowed a = true := by
  unfold Strings.allowed at *
  rw [List.all_append,List.length_append] at ok
  obtain ⟨each,size⟩ := Bool.and_eq_true_iff.mp ok
  exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp each).1,
    decide_eq_true (Nat.le_trans (Nat.le_add_right _ _) (of_decide_eq_true size))⟩

theorem adds (h : World) (ok : Strings.allowed (a ++ join bs) = true) :
    Adds h a bs (a ++ join bs) := by
  induction bs generalizing a with
  | nil => rw [join,List.append_nil];exact .done
  | cons b bs ih =>
    rw [join,← List.append_assoc] at ok ⊢
    exact .next (Input.evaluated (t := .add a b) (allowed_left ok) h) (ih ok)

theorem evaluated (h : World) (nonempty : (terms xs).isEmpty = false)
    (ok : Strings.allowed (join (blocks xs)) = true) : Evaluated h xs (join (blocks xs)) := by
  rw [← same_input] at ok ⊢
  cases form : terms xs with
  | nil => rw [form] at nonempty;cases nonempty
  | cons a bs =>
    rw [form] at ok
    exact ⟨a,bs,form,rfl,adds h ok⟩

end JsProof.Test262.RegExpPassage
