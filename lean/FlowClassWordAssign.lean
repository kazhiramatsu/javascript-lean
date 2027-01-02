import FlowClassWordProjection

/-! Evaluate the primitive before resolving the assignment target. The Set receiver is the prototype. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpWord.BindingFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine isolate expectTrue Confirms)
open RegExpActions.AdvanceFlow (read read_iff)
open RegExpMatch.AccessFlow (load reads)
open StringScripts (World getter)
open StringScripts.StringFlow (Code V fire fires primitive primitive_effect)
open PrimitiveHome (key)
variable {h t : World} {b d : Binding} {a : Argument}

def write (v : V) : Code Binding :=
  (load RegExpIterator.globalId (key "RegExp")).bind fun
  | .object ctor =>
    (load ctor (key "prototype")).bind fun
    | .object o =>
      (Flow.OrdinaryAccess.set fire o exec v (.object o) 1).bind fun
      | .normal true => .read fun h => .done ⟨v,h.extra.issued⟩
      | _ => .blocked "failed exec assignment"
    | _ => .blocked "missing prototype"
  | _ => .blocked "missing RegExp"

def install (b : Binding) (a : Argument) : Code Binding :=
  (project b).bind fun _ => (primitive a.atom).bind write

theorem installed (ok : Replaced b a d) :
    Runs machine (install b a) b.realm.heap d d.realm.heap := by
  have arg := Flow.Linear.runs_iff.mpr ((primitive_effect a.atom b.realm.heap).trans ok.input)
  exact .bind (project_iff.mpr ⟨reentry _,rfl⟩)
    (.bind arg (.bind (reads.mpr ok.prototype) (.bind (reads.mpr ok.receiver)
      (.bind ((Flow.OrdinaryAccess.set_iff fires ..).mpr (Objects.set_iff.mp ok.assigned))
        (.read .done)))))

end JsProof.Test262.RegExpWord.BindingFlow
