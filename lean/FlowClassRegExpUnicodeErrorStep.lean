import FlowClassRegExpUnicodeErrorCall
import FlowSeries

/-! A thrown value bypasses the callback suffix. The outer assertion
    consumes it by reading its constructor in the updated heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpUnicodeError.ErrorFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine Confirms)
open StringScripts (World)
open StringScripts.StringFlow (Code V)
open RegExpMatch.AccessFlow (check_effect checked path path_effect resolves)
open RegExpInvalid (ops regexpName syntaxName syntaxPrototype)
open RegExpInvalid.ErrorFlow (call call_iff recognized literal_eq option_eq literal_effect option_effect)
open RegExpFault (Input)
open RegExpStrict (invalid)

theorem interrupted {h x} (known : Extends h) (ok : Step h x)
    (k : V → Code (Objects.Completion V)) :
    Runs machine (Flow.ObjectEffect.next (attempt x) k) h (raised h) (next h).2 :=
  .bind ((attempt_iff known).mpr ⟨ok,rfl,rfl⟩) .done

def observe : Objects.Completion V → Code Unit
  | .throwValue (.object i) => RegExpMatch.AccessFlow.check (readBack i)
  | _ => .blocked "expected a thrown SyntaxError instance"

def row (x : Input) : Code Unit := (attempt x).bind observe

theorem row_iff {h x t} (known : Extends h) :
    Runs machine (row x) h () t ↔ Step h x ∧ t = (next h).2 := by
  rw [row,Runs.bind_iff]
  constructor
  · rintro ⟨_,_,first,seen⟩
    obtain ⟨ok,rfl,rfl⟩ := (attempt_iff known).mp first
    exact ⟨ok,((check_effect (readBack (next h).1) _).run.mp seen).2⟩
  rintro ⟨ok,rfl⟩
  exact ⟨_,_,(attempt_iff known).mpr ⟨ok,rfl,rfl⟩,
    (check_effect ..).run.mpr ⟨checked.mpr ok.expected,rfl⟩⟩

end JsProof.Test262.RegExpUnicodeError.ErrorFlow
