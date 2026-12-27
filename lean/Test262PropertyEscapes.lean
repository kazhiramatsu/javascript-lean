import RegExpPropertyData
import RegExpPropertySpelling
import Test262Source

/-!
Positive Script execution for the pinned regExpUtils.js helper. A
successful anchored test immediately returns undefined. The alternate
per-symbol path is unnecessary, but every symbol also satisfies its
class. The names are immutable lexical bindings in a fresh harness realm.
Nothing outside this grammar, in particular a stateful regexp, can use
this rule.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.PropertyEscapes
open Values (Text)
open RegExp.Property
open RegExp.Property.Spelling

def entry (code : Nat) := UCD.catalogue.lookup code

def atom (code : Nat) (negative : Bool) : Atom := ⟨(entry code).table,negative⟩

/-- Successful tests take the first return path of testPropertyEscapes.
    Both the argument and the diagnostic for a call have this spelling. -/
inductive Calls (a : Atom) (s : Text) : List String → Prop where
  | done : Calls a s []
  | next {alias rest} :
      Denotes UCD.catalogue alias a.table →
      Matches a s → Calls a s rest → Calls a s (alias :: rest)

theorem allCalls {id : Nat} {n : Bool} {s : Text} (h : Matches (atom id n) s)
    {ns : List String} (subset : ∀ x ∈ ns, x ∈ (entry id).names) :
    Calls (atom id n) s ns := by
  induction ns with
  | nil => exact .done
  | cons x xs ih =>
    exact .next (lookup_denotes (subset x (.head _))) h
      (ih fun y mem => subset y (.tail _ mem))

structure Checked (id : Nat) (negative : Bool) (b : Block) : Prop where
  string : Succeeds (atom id negative) b
  calls : Calls (atom id negative) (text b.points) (entry id).names

theorem checked {id : Nat} {n : Bool} {b : Block} (h : b.ok (atom id n) = true) :
    Checked id n b :=
  let run := passes h
  ⟨run,allCalls run.whole (fun _ mem => mem)⟩

/-- Any's negative sample is the empty string and its regexp has no plus.
    Its only possible initial position is zero. No character is available. -/
inductive Last (id : Nat) : Option Block → Prop where
  | more {b} : Checked id true b → Last id (some b)
  | empty : (entry id).names = ["Any"] → Denotes UCD.catalogue "Any" (atom id true).table →
      (∀ rest, ¬ Consume (atom id true) [] rest) → Last id none

def validLast (id : Nat) : Option Block → Bool
  | some b => b.ok (atom id true)
  | none => decide ((entry id).names = ["Any"])

theorem valid_last {id : Nat} {b : Option Block} (ok : validLast id b = true) : Last id b := by
  cases b with
  | some block => exact .more (checked ok)
  | none =>
    have names : (entry id).names = ["Any"] := of_decide_eq_true ok
    have inside : "Any" ∈ (entry id).names := by rw [names]; exact .head _
    exact .empty names (lookup_denotes inside) (fun _ h => Nat.not_lt_zero _ h.advances)

structure Program where
  code : Nat
  positive : Block
  negative : Option Block

def Program.source (p : Program) :=
  build false (entry p.code).names p.positive ++ endText (entry p.code).names p.negative

def Program.check (p : Program) : Bool :=
  decide (p.code < UCD.count) && !(entry p.code).names.isEmpty &&
    p.positive.ok (atom p.code false) && validLast p.code p.negative

structure Executes (strict : Bool) (effective : String) (p : Program) : Prop where
  source : ∃ header, headerOK header = true ∧ effective = script strict (header ++ p.source)
  known : p.code < UCD.count
  aliases : (entry p.code).names ≠ []
  matched : Checked p.code false p.positive
  excluded : Last p.code p.negative

def Pass (strict : Bool) (effective : String) := ∃ p, Executes strict effective p

theorem pass {header pos neg : String} {id : Nat} {a : Block} {b : Option Block}
    (trivia : headerOK header = true)
    (first : pos = build false (entry id).names a)
    (last : neg = endText (entry id).names b)
    (ok : (Program.mk id a b).check = true)
    (strict : Bool) : Pass strict (script strict (header ++ (pos ++ neg))) := by
  obtain ⟨pair,second⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨info,positive⟩ := Bool.and_eq_true_iff.mp pair
  obtain ⟨bound,existsNames⟩ := Bool.and_eq_true_iff.mp info
  refine ⟨⟨id,a,b⟩,⟨header,trivia,?_⟩,of_decide_eq_true bound,?_,checked positive,valid_last second⟩
  · rw [first,last]; rfl
  · intro absent
    rw [absent] at existsNames
    contradiction

end JsProof.Test262.PropertyEscapes
