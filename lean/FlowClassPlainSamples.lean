import FlowClassPlainSlots

/-! Both examples start with a freshly boxed single-code-unit string.
    The altered heaps differ from the genuine ones in its internal value. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringReplacePlain.PlainFlow
open Objects
open Values (Text Datum)
open Flow (Runs)
open Flow.Linear (effect sequence machine expectTrue Confirms)
open StringScripts (World State operations)
open StringScripts.StringFlow (Code V OutcomeCode)
open RegExpMatch.AccessFlow (checked check_effect resolves path path_effect)
open StringPatternBorrow (Frame initial)
open StringPatternOrder (receiver)
open RegExpIterator (globalId)
open PrimitiveHome (key)

def parseSource (src : String) : Option Program := do
  let .ok tokens := lexAll src | none
  parse tokens

def Accepted (test : Program → Prop) (src : String) : Prop :=
  ∃ p, parseSource src = some p ∧ test p

theorem rejected {src p} (read : parseSource src = some p) (bad : check p = false)
    (prior : SlotVerified p) : Accepted SlotVerified src ∧ ¬ Accepted Verified src := by
  refine ⟨⟨p,read,prior⟩,?_⟩
  rintro ⟨p',other,ok⟩
  rw [read] at other
  cases other
  have yes := verified_iff.mp ok
  rw [bad] at yes
  cases yes

def idBox := initial.nodes.length
def frame := receiver (.object idBox)

def box (s : Text) : World := { (initial.allocate (StringScripts.proto 13)).2 with
    extra.wrappers := [(idBox,.primitive (.text s))] }

theorem received_a : Received initial (.convert (.text [97]) true) frame (box [97]) :=
  received (by rfl)

theorem selected : StringPatternBorrow.Selected frame .replace (box [97]) (box [97]) :=
  StringPatternBorrow.selected (by rfl)

theorem cannot_change {t : World} (same : t.extra = (box [97]).extra)
    (edit : t.extra = (box [98]).extra) : False := by
  have no : (box [97]).extra.wrappers ≠ (box [98]).extra.wrappers := by decide
  exact no (congrArg StringScripts.State.wrappers (same.symm.trans edit))

end JsProof.Test262.StringReplacePlain.PlainFlow
