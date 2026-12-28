import ObjectRegExpPunctuation

/-! A finite grammar for a dynamically assembled nested expression.
Indices increase on entry to a capturing group. Non-capturing groups
consume no index. The original text and the compiled literal atoms
come from the same WordCharacters in the absence of ignoreCase. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpNest
open Values (Text)
open Strings.WordPattern (word Basic)
open RegExpCore (Pattern)
open RegExpPunctuation (singleton)

def opening : Bool → Text
  | true => [40]
  | false => [40,63,58]

def closing : Text := [41]

def copies (part : Text) : Nat → Text
  | 0 => []
  | k+1 => part ++ copies part k

theorem append_copy (part : Text) (k : Nat) :
    copies part k ++ part = copies part (k+1) := by
  induction k with
  | zero => rw [copies,copies,copies,List.append_nil];rfl
  | succ k ih => rw [copies,List.append_assoc,ih];rfl

theorem size (part : Text) (n : Nat) : (copies part n).length = n * part.length := by
  induction n with
  | zero => rw [copies,Nat.zero_mul];rfl
  | succ n ih => rw [copies,List.length_append,ih,Nat.succ_mul,Nat.add_comm]

def spelling (capture : Bool) (s : Text) (n : Nat) :=
  copies (opening capture) n ++ s ++ copies closing n

theorem wrap (g : Bool) (s : Text) (n : Nat) :
    spelling g s (n+1) = opening g ++ spelling g s n ++ closing := by
  unfold spelling
  rw [copies,← append_copy closing]
  simp only [List.append_assoc]

def wordPattern : Text → Pattern
  | [] => .empty
  | c :: xs => .seq (.one (singleton c)) (wordPattern xs)

inductive Sequence : Text → Pattern → Prop
  | empty : Sequence [] .empty
  | next : Basic u → Sequence xs p → Sequence (u::xs) (.seq (.one (singleton u)) p)

theorem sequenced {s : Text} (ok : s.all word = true) : Sequence s (wordPattern s) := by
  induction s with
  | nil => exact .empty
  | cons c xs ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    exact .next (Strings.WordPattern.word_iff.mp head) (ih tail)

def nested (s : Text) : Bool → Nat → Nat → Pattern
  | _,_,0 => wordPattern s
  | true,i,n+1 => .group i (nested s true (i+1) n)
  | false,i,n+1 => nested s false i n

def captures (g : Bool) (n : Nat) := if g then n else 0

inductive Compiled : Nat → Text → Pattern → Nat → Prop
  | words : Sequence s p → Compiled i s p i
  | group : Compiled (i+1) s p j →
      Compiled i (opening true ++ s ++ closing) (.group i p) j
  | passive : Compiled i s p j → Compiled i (opening false ++ s ++ closing) p j

theorem grammar {s : Text} (ok : s.all word = true) (g : Bool) (i n : Nat) :
    Compiled i (spelling g s n) (nested s g i n) (i + captures g n) := by
  induction n generalizing i with
  | zero =>
    have z : captures g 0 = 0 := by cases g <;> rfl
    rw [spelling,copies,copies,List.nil_append,List.append_nil,z,Nat.add_zero,nested]
    exact .words (sequenced ok)
  | succ n ih =>
    rw [wrap]
    cases g with
    | false => exact .passive (ih _)
    | true =>
      change Compiled _ _ _ (i+n.succ)
      rw [Nat.add_succ i n,← Nat.succ_add i n]
      exact .group (ih _)

theorem no_slots (s : Text) : (wordPattern s).slots = [] := by
  induction s with
  | nil => rfl
  | cons u s ih => rw [wordPattern,Pattern.slots,ih];rfl

theorem slot_count (s : Text) (g : Bool) (i n : Nat) :
    (nested s g i n).slots.length = captures g n := by
  induction n generalizing i with
  | zero => rw [nested,no_slots];cases g <;> rfl
  | succ n ih =>
    cases g with
    | false => exact ih _
    | true => rw [nested,Pattern.slots,List.length_cons,ih];rfl

end JsProof.Objects.RegExpNest
