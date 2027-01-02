import FlowClassWordTurn
import FlowClassRegExpStepCompare

/-! Compare the entry list, safe index, SameValue and input. A final
    validator consumes one extra request and checks exhaustion. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpWord.WordFlow
open Objects
open Values (Text Number)
open Flow (Runs)
open Flow.Linear (machine effect sequence expectTrue Confirms)
open Flow.ResultAllocation (Padding make created_iff)
open RegExpActions.AdvanceFlow (read read_iff)
open Strings.WordPattern (Cursor Reply Step single hit miss done)
open Strings.RegExpIteration (Item Match)
open Strings.Composition (text)
open StringScripts (World State proto)
open StringScripts.StringFlow (Code V allocate fires fire)
open PrimitiveHome (key)
variable {h t : World} {g : Bool} {s : Text} {c : Cursor} {r : Reply} {v : V}
  {i u j : Nat} {pad : Padding}
open RegExpSteps.StepFlow (Schedule front)
variable {xs : List Match} {x : Match}

def fields (actual want : Match) : Code Unit :=
  (((expectTrue (decide (actual.entries = want.entries))).bind fun _ =>
    expectTrue (decide (want.index ≤ ArraySearch.limit))).bind fun _ =>
    expectTrue ((Number.ofNat actual.index).sameValue (.ofNat want.index))).bind fun _ =>
    expectTrue (decide (actual.subject = want.subject))

theorem compare_iff {a b} :
    Runs machine (fields a b) h () t ↔ StringMatchIterator.Matches a b ∧ t = h := by
  have eq : Confirms h (fields a b) _ :=
    (((Confirms.test ..).conj (Confirms.test ..)).conj (Confirms.test ..)).conj
      (Confirms.test ..)
  rw [eq.run,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    decide_eq_true_eq,decide_eq_true_eq]
  exact ⟨fun ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩ => ⟨⟨a,b,c,d⟩,e⟩,
    fun ⟨⟨a,b,c,d⟩,e⟩ => ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩⟩

def checkMatch (r : Reply) (want : Match) : Code Unit :=
  match r.item with
  | .result actual => fields actual want
  | _ => .blocked "word match expected"

theorem match_iff :
    Runs machine (checkMatch r x) h () t ↔
      ∃ m, r.item = .result m ∧ StringMatchIterator.Matches m x ∧ t = h := by
  rw [checkMatch]
  cases r.item with
  | undefined =>
    constructor
    · intro bad;cases bad
    rintro ⟨_,bad,_⟩;cases bad
  | result actual =>
    rw [compare_iff]
    exact ⟨fun ok => ⟨actual,rfl,ok⟩,fun ⟨_,eq,ok⟩ => by cases eq;exact ok⟩

def stop (r : Reply) : Code Unit :=
  expectTrue (decide (r.item = .undefined ∧ r.after = .completed))

theorem stop_iff :
    Runs machine (stop r) h () t ↔ (r.item = .undefined ∧ r.after = .completed) ∧ t = h := by
  rw [stop,(Confirms.test ..).run,decide_eq_true_eq]

def walk (p : Schedule) (v : V) (g : Bool) (s : Text) (c : Cursor) : List Match → Code Unit
  | [] => (turn (front p) v g s c).bind stop
  | x::xs =>
    (turn (front p) v g s c).bind fun r => (checkMatch r x).bind fun _ =>
      walk p.tail v g s r.after xs

def History (v : V) (g : Bool) (s : Text) (c : Cursor) (h : World) (xs : List Match) (t : World) :=
  ∃ p, Flow.VM.Trace Flow.Linear.expansion
    (Flow.VM.start (walk p v g s c xs) h) (Flow.VM.start (.done ()) t)

end JsProof.Test262.RegExpWord.WordFlow
