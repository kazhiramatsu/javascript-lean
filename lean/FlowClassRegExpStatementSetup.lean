import FlowClassRegExpStatementPair

/-! Declaration instantiation is separate from evaluation. A function is
    bound before the first statement and a class is still uninitialized. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpStatement.StatementFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch isolate)
open StringScripts (World getter)
open StringScripts.StringFlow (Code V allocate fire fires)
open PrimitiveHome (key)
open RegExpIterator (globalId)
open StringFlags (Realm)
open RegExpModifier (initial createRx)
open RegExpModifier.ModifierFlow (createPlan create_iff)

open Flow.ScriptCell (declareFunction function_iff function_frame)

def setup : Form → Code Unit
  | .functionDecl name =>
    (makePair name true).bind fun ids =>
      declareFunction fire globalId (key name) ids.1
  | _ => .done ()

theorem setup_iff {x h t} : Runs machine (setup x) h () t ↔ prepare h x = some t := by
  cases x with
  | functionDecl name =>
    rw [setup,Flow.Linear.joined,pair_effect,prepare]
    cases pair h name true with
    | mk f rest =>
      cases rest with | mk p u =>
      constructor
      · rintro ⟨_,_,eq,run⟩
        cases eq
        exact (function_iff fires).mp run
      exact fun hit => ⟨(f,p),u,rfl,(function_iff fires).mpr hit⟩
  | _ =>
    constructor
    · intro done; cases done; rfl
    · intro eq; cases eq; exact .done

theorem setup_frame (ok : Runs machine (setup x) h () t) (ne : j ≠ globalId)
    (node : h.node j = some o) : t.node j = some o := by
  cases x with
  | functionDecl name =>
    obtain ⟨⟨f,p⟩,u,alloc,decl⟩ := Runs.bind_iff.mp ok
    exact (function_frame ((function_iff fires).mp decl) ne).trans
      ((linked_pair alloc).old _ _ node)
  | _ => cases ok; exact node

theorem reconstruct {x : Form} (known : h.node globalId = some root)
    (ok : Prepared h x t) : ∃ u, Runs machine (setup x) h () u := by
  cases ok with
  | @functionDecl name f p u result made assigned =>
    obtain ⟨o,_,old,slot,ext,_⟩ := assigned
    cases Option.some.inj ((made.old _ _ known).symm.trans old)
    have saved := (linked h name true).old _ _ known
    exact ⟨_,setup_iff.mpr (Flow.ScriptCell.fresh saved slot ext)⟩
  | _ => exact ⟨_,.done⟩

end JsProof.Test262.RegExpStatement.StatementFlow
