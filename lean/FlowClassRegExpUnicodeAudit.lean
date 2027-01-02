import FlowClassRegExpUnicodeField

/-! Observe the actual match result and post-call cursor.
    Each assertion is checked in the same final heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpUnicodeExec.ExecFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms)
open StringScripts (World getter wrapperPrototype)
open StringScripts.StringFlow (Code V fire fires allocate)
open Values (Text Datum)
open RegExpMatch.AccessFlow (load load_effect path_effect resolves)
open RegExpCursor (Context)
open RegExpUnicode (Edition)
variable {h t : World} {i : ObjectId} {book : Edition} {c : Context} {s : Text}

open RegExpItems.ItemFlow (existsAt exists_effect goal goal_effect)
open RegExpArray.ArrayFlow (sample sample_effect saw_iff)

def inspectOne (i : ObjectId) : Result → Goal → Code Unit
  | .normal (some j),.array g => (existsAt j).bind fun _ => goal j g
  | .normal (some j),.text k f d => nestedRead j k f d
  | .normal _,.offset d => sample i RegExpExec.lastKey d
  | .normal none,.miss => .done ()
  | .typeError,.locked => .done ()
  | _,_ => .blocked "unexpected match result"

theorem one_effect (i r g h) : Confirms h (inspectOne i r g) (inspect i h r g) := by
  rcases r with (_|_)|_|_ <;> cases g <;> try rfl
  all_goals first
    | exact (exists_effect ..).conj (goal_effect ..)
    | exact nested_effect ..
    | exact sample_effect ..

def inspectAll (i : ObjectId) (r : Result) : List Goal → Code Unit
  | [] => .done ()
  | g::gs => (inspectOne i r g).bind fun _ => inspectAll i r gs

theorem all_effect (i r gs h) :
    Confirms h (inspectAll i r gs) (gs.all (inspect i h r)) := by
  induction gs with
  | nil => rfl
  | cons g gs ih => exact (one_effect i r g h).conj ih

def Live (h : World) (result : Result) := ∀ j, result = .normal (some j) → (h.node j).isSome = true

theorem accepted {r g} (live : Live h r) (ok : Observed i h r g) : inspect i h r g = true := by
  cases ok with
  | array yes =>
    exact (Bool.and_eq_true ..).mpr ⟨live _ rfl,RegExpItems.ItemFlow.accepted yes⟩
  | text yes => exact nested_iff.mpr yes
  | offset yes => rw [inspect]; exact saw_iff.mpr yes
  | miss | locked => rfl

theorem inspect_iff {r gs} (allocated : Allocated h r) (live : Live h r) :
    Runs machine (inspectAll i r gs) h () t ↔ (∀ g ∈ gs, Observed i h r g) ∧ t = h := by
  rw [(all_effect ..).run]
  refine ⟨fun ⟨ok,same⟩ => ⟨every allocated ok,same⟩,?_⟩
  rintro ⟨all,rfl⟩
  refine ⟨?_,rfl⟩
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    exact Bool.and_eq_true_iff.mpr
      ⟨accepted live (all g (.head _)),ih (fun a mem => all a (.tail _ mem))⟩

end JsProof.Test262.RegExpUnicodeExec.ExecFlow
