import ObjectIntlOptionBoxInputs
import ObjectIntlEmptyOptionsSpread

/-!
Two inherited, frozen data properties determine RelativeTimeFormat slots.
The resolved record has its own writable properties. This explicitly
avoids using ordinary assignment to write through the inherited data.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.OptionBox
open Filter (Memory State)
open Values (Text)
open Options (ascii field)
open Options.Record (Applied decoded string)
open Snapshot (Payload Returned afterwards returned output)
open EmptyOptions (Inner inner)

def actual (on : Bool) (s : String) : Value := if on then datum s else .undef

abbrev Lookup (b : Bool) (p : Specimen) (id : SymbolId) (k : String) (v : Value) :=
  ∀ call, Get call (ready b p id) 8 (field k) (.object 8) 3 (.normal v,ready b p id)

structure OptionsIn (b : Bool) (p : Specimen) (id : SymbolId) : Prop where
  prepares : Received b p id
  matcher : Lookup b p id "localeMatcher" .undef
  numbers : Lookup b p id "numberingSystem" .undef
  style : Lookup b p id "style" (actual b "short")
  numeric : Lookup b p id "numeric" (actual b "auto")
  matcherDefault : Applied [] .relative "localeMatcher" .undef (ascii "best fit")
  styleUsed : Applied [] .relative "style" (actual b "short") (ascii (if b then "short" else "long"))
  numericUsed : Applied [] .relative "numeric" (actual b "auto") (ascii (if b then "auto" else "always"))

theorem optionsIn (b : Bool) (p : Specimen) (id : SymbolId) :
    OptionsIn b p id := by
  refine ⟨received _ _ _,?_,?_,?_,?_,decoded [] rfl,decoded [] ?_,decoded [] ?_⟩
  · intro call; cases b <;> cases p <;> exact get_iff.mpr rfl
  · intro call; cases b <;> cases p <;> exact get_iff.mpr rfl
  · intro call; cases b <;> cases p <;> exact get_iff.mpr rfl
  · intro call; cases b <;> cases p <;> exact get_iff.mpr rfl
  · cases b <;> rfl
  · cases b <;> rfl

structure ReturnedOptions (b : Bool) (d : Payload) (h : Memory) : Prop where
  enter : ∀ tags i, Returned .relative b d (register tags i .relative) i h
  style : ∀ call, Get call (afterwards .relative b d h) h.nodes.length (field "style")
      (.object h.nodes.length) 2
      (.normal (datum (if b then "short" else "long")),afterwards .relative b d h)
  numeric : ∀ call, Get call (afterwards .relative b d h) h.nodes.length (field "numeric")
      (.object h.nodes.length) 2
      (.normal (datum (if b then "auto" else "always")),afterwards .relative b d h)

theorem returnedOptions (b : Bool) (d : Payload) (h : Memory) : ReturnedOptions b d h := by
  have hit : (afterwards .relative b d h).node h.nodes.length = some (output .relative b d) :=
    h.node_allocate _
  refine ⟨fun tags i => returned _ _ _ (initialized_here tags i .relative) _,?_,?_⟩
  · intro call
    exact ⟨some ⟨_,.fresh _⟩,.own hit rfl,.data⟩
  · intro call
    exact ⟨some ⟨_,.fresh _⟩,.own hit rfl,.data⟩

structure Relative (b : Bool) (d : Payload) (id : SymbolId) (p : Specimen) : Prop where
  reads : OptionsIn b p id
  nested : Inner (ready b p id) d.numbers
  returns : ∀ h, ReturnedOptions b d h

theorem relative (b : Bool) (d : Payload) (id : SymbolId) (p : Specimen) :
    Relative b d id p :=
  ⟨optionsIn _ _ _,inner _ _,fun _ => returnedOptions _ _ _⟩

end JsProof.Objects.Intl.OptionBox
