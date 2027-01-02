import FlowClassWordEntries

/-! The payload array precedes the result allocation. Coercion for
    this matcher returns the one nonempty code unit and leaves the array intact. -/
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

def payload (s : Text) (g : Bool) (i u : Nat) : Code ObjectId :=
  (allocate (array s i u)).bind fun j =>
    if g then (stringify u j).bind fun _ => .done j else .done j

theorem payload_iff (valid : Text.Representable [u]) :
    Runs machine (payload s g i u) h j t ↔ h.allocate (array s i u) = (j,t) := by
  have fixed : effect (payload s g i u) h = some (h.allocate (array s i u)) := by
    rw [payload,sequence]
    change (some (h.allocate (array s i u)) : Option (ObjectId × World)).bind _ = _
    rw [Option.bind_some]
    cases g with
    | false => rfl
    | true =>
      rw [ite_eq_left rfl,sequence,
        Flow.Linear.runs_iff.mp (stringified (h.node_allocate _) valid)]
      rfl
  rw [Flow.Linear.runs_iff,fixed]
  exact ⟨Option.some.inj,congrArg some⟩

def produce (p : Padding) (s : Text) (g : Bool) (i u : Nat) : Code Unit :=
  (payload s g i u).bind fun j =>
  (output p (.object j) false).bind fun _ => validate s i u j

theorem produced (valid : Text.Representable [u]) :
    (∃ p, Runs machine (produce p s g i u) h () t) ↔
      Delivered g h (.result (single s i u)) t := by
  constructor
  · rintro ⟨p,ok⟩
    obtain ⟨j,mid,built,tail⟩ := Runs.bind_iff.mp ok
    have alloc := (payload_iff valid).mp built
    have fresh := h.allocate_fresh (array s i u)
    have node := h.node_allocate (array s i u)
    rw [alloc] at fresh node
    obtain ⟨_,_,yielded,last⟩ := Runs.bind_iff.mp tail
    obtain ⟨fields,rfl⟩ := validate_iff.mp last
    exact .matched alloc fresh node (fun _ =>
      ⟨(read_match node).element,Strings.coerce_iff.mp (Strings.Composition.as_text valid _ _),
        fun bad => nomatch bad⟩) (output_iff.mp ⟨p,yielded⟩) fields
  intro ok
  cases ok with
  | matched made _ _ _ returned fields =>
    obtain ⟨p,yielded⟩ := output_iff.mpr returned
    exact ⟨p,.bind ((payload_iff valid).mpr made)
      (.bind yielded (validate_iff.mpr ⟨fields,rfl⟩))⟩

end JsProof.Test262.RegExpWord.WordFlow
