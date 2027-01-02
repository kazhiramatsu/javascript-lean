import FlowClassStringCreationObserve
import FlowLinearIsolate
import Test262StringPair

/-! Primitive initialization preserves the heap. The construct branch creates
    the wrapper through String's actual global binding. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringPair.PairFlow
open Objects (Key)
open Flow.Linear (effect sequence machine fetch insist isolate)
open Flow.Linear.Query (Reads)
open StringScripts (World State)
open StringScripts.StringFlow (Code V fire fires)
open GeneratorMeta (key num)
open StringCreation.CreationFlow (call call_iff kind kind_reads verify verify_effect)

def initialValue : Init → Code V
  | .text s => .done (.primitive (.text s))
  | .concat s t =>
    (.done s : Code Values.Text).bind fun a =>
      (.done t : Code Values.Text).bind fun b => .done (.primitive (.text (a ++ b)))
  | .construct a => (call (ctor a)).bind fun
    | .normal (.object i) => .done (.object i)
    | _ => .blocked "expected String wrapper"

theorem initialized {x h v t} :
    Flow.Runs machine (initialValue x) h v t ↔ Evaluated h x (v,t) := by
  constructor
  · intro ran
    cases x with
    | text => cases ran; exact .text
    | concat =>
      obtain ⟨_,_,first,rest⟩ := Flow.Runs.bind_iff.mp ran
      cases first
      obtain ⟨_,_,second,done⟩ := Flow.Runs.bind_iff.mp rest
      cases second
      cases done
      exact .concat
    | construct =>
      obtain ⟨answer,_,hit,done⟩ := Flow.Runs.bind_iff.mp ran
      rcases answer with (_|_|_) <;> try solve | cases done
      rename_i value
      cases value <;> cases done
      exact .construct (call_iff.mp hit)
  intro made
  cases made with
  | text => exact .done
  | concat => exact .bind .done (.bind .done .done)
  | construct got => exact .bind (call_iff.mpr got) .done

end JsProof.Test262.StringPair.PairFlow
