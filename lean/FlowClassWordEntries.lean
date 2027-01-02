import FlowClassWordOutput
import FlowClassStringJoin

/-! Read the five fields of the actual match array. For global exec,
    also coerce its zero entry before delivering the iterator result. -/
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

def validate (s : Text) (i u j : Nat) : Code Unit :=
  (read j Assign.lengthKey (.primitive (.number (.ofNat 1)))).bind fun _ =>
  (read j (key "0") (text [u])).bind fun _ =>
  (read j (key "index") (.primitive (.number (.ofNat i)))).bind fun _ =>
  (read j (key "input") (text s)).bind fun _ =>
    read j (key "groups") .undef

theorem validate_iff :
    Runs machine (validate s i u j) h () t ↔ MatchReads s i u j h ∧ t = h := by
  constructor
  · intro ok
    obtain ⟨_,_,first,x1⟩ := Runs.bind_iff.mp ok
    obtain ⟨length,rfl⟩ := read_iff.mp first
    obtain ⟨_,_,second,x2⟩ := Runs.bind_iff.mp x1
    obtain ⟨elem,rfl⟩ := read_iff.mp second
    obtain ⟨_,_,third,x3⟩ := Runs.bind_iff.mp x2
    obtain ⟨index,rfl⟩ := read_iff.mp third
    obtain ⟨_,_,fourth,fifth⟩ := Runs.bind_iff.mp x3
    obtain ⟨input,rfl⟩ := read_iff.mp fourth
    obtain ⟨groups,rfl⟩ := read_iff.mp fifth
    exact ⟨⟨length,elem,index,input,groups⟩,rfl⟩
  rintro ⟨ok,rfl⟩
  exact .bind (read_iff.mpr ⟨ok.length,rfl⟩)
    (.bind (read_iff.mpr ⟨ok.element,rfl⟩)
      (.bind (read_iff.mpr ⟨ok.index,rfl⟩)
        (.bind (read_iff.mpr ⟨ok.input,rfl⟩) (read_iff.mpr ⟨ok.groups,rfl⟩))))

def stringify (u j : Nat) : Code Unit :=
  (read j (key "0") (text [u])).bind fun _ =>
  (Flow.PatternActions.text StringCalls.ArgumentFlow.methods StringCalls.ops (text [u])).bind fun
  | .normal value => expectTrue (decide (value = [u] ∧ value ≠ []))
  | _ => .blocked "word entry conversion failed"

theorem stringified (node : h.node j = some (array s i u))
    (valid : Text.Representable [u]) : Runs machine (stringify u j) h () h :=
  .bind (read_iff.mpr ⟨(read_match node).element,rfl⟩)
    (.bind ((Flow.PatternActions.text_iff (ops := StringCalls.ops)
      StringCalls.ArgumentFlow.models (text [u])).mpr (Strings.Composition.as_text valid _ _))
        ((Confirms.test ..).run.mpr ⟨decide_eq_true ⟨rfl,fun bad => nomatch bad⟩,rfl⟩))

end JsProof.Test262.RegExpWord.WordFlow
