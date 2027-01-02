import FlowClassWordLookup

/-! The word matcher visits individual UTF-16 units. Before the
    requested start index it must continue even at a word character. -/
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

open Strings.WordPattern (word scan First Missing)

def search (n : Nat) : Text → Code (Option (Nat × Nat))
  | [] => .done none
  | x::xs => .read fun _ =>
    if n = 0 ∧ word x = true then .done (some (0,x))
    else (search (n-1) xs).bind fun found =>
      .done (found.map (fun p => (p.1+1,p.2)))

theorem search_effect (n s h) : effect (search n s) h = some (scan n s,h) := by
  induction s generalizing n with
  | nil => rfl
  | cons x xs ih =>
    rw [search,effect,scan]
    by_cases yes : n = 0 ∧ word x = true
    · rw [ite_eq_left yes,ite_eq_left yes];rfl
    rw [ite_eq_right yes,ite_eq_right yes,sequence,ih]
    rfl

theorem search_iff {n found} :
    Runs machine (search n s) h found t ↔ scan n s = found ∧ t = h := by
  rw [Flow.Linear.runs_iff,search_effect]
  exact ⟨fun ok => by cases ok;exact ⟨rfl,rfl⟩,fun ⟨eq,back⟩ => by rw [eq,back]⟩

theorem first {n} :
    Runs machine (search n s) h (some (i,u)) t ↔ First s n i u ∧ t = h :=
  search_iff.trans (and_congr Strings.WordPattern.scan_iff Iff.rfl)

theorem exhausted {n} :
    Runs machine (search n s) h none t ↔ Missing s n ∧ t = h :=
  search_iff.trans (and_congr Strings.WordPattern.missing_iff Iff.rfl)

end JsProof.Test262.RegExpWord.WordFlow
