import FlowClassRegExpDispatch
import FlowClassRegExpFlagsAccess
import FlowClassRegExpEntry
import FlowClassRegExpModifierFile
import Test262RegExpIdentity

/-! IsRegExp reads @@match with the branded flag callbacks.
    Undefined falls back to the original slot. An abrupt getter
    stops the operation before any use of constructor identity. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpCopy.CopyFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open Values (Text)
open RegExpModifier (Source Entered ctorName entered createRx)
open RegExpModifier.ModifierFlow (createPlan create_iff scopeAfter reconstruct)
open RegExpMatch.AccessFlow (check_effect checked)
open RegExpContext (Literal)
open RegExpContext.ContextFlow (Plan heapCell)
open StringScripts (World State matchKey)
open StringScripts.StringFlow (Code OutcomeCode V)
open StringFlags (Realm Scope original)

open RegExpDispatch (Mode Choice)
open StringFlags.FlagFlow (handler handles)
open RegExpCoercion.CoerceFlow (native_iff)
open Flow.Linear (effect_of_implements)

def inquiry (scope : Scope) (i : ObjectId) : OutcomeCode Bool :=
  Flow.ObjectEffect.next (Flow.FlagSchedule.access (handler scope) StringFlags.accessor 3 i matchKey)
    fun v => .done (.normal (if v = .undef then (original scope i).isSome
      else Objects.Properties.truthy v))

theorem inquiry_effect (scope i h) :
    effect (inquiry scope i) h = StringFlags.isRegExp scope h (.object i) := by
  rw [inquiry,Flow.ObjectEffect.next,sequence,
    effect_of_implements (Flow.FlagSchedule.access_iff (handles scope) _ _ _ _) h,
    StringFlags.isRegExp,StringFlags.read]
  cases RegExpFlags.access (StringFlags.getter scope) StringFlags.accessor 3 h i matchKey with
  | none => rfl
  | some pair => rcases pair with ⟨(_|_|_),t⟩ <;> rfl

def dispatch (scope : Scope) (i : ObjectId) (s : Text) (mode : Mode) (flags : V) :
    OutcomeCode Choice :=
  Flow.PatternDispatch.dispatch (RegExpCoercion.CoerceFlow.native scope)
    (operations scope i s) (original scope) (inquiry scope i) mode i flags

theorem dispatch_iff {scope i s mode flags h out t} :
    Runs machine (dispatch scope i s mode flags) h out t ↔
      RegExpDispatch.Ran (operations scope i s) (original scope) mode h i flags (out,t) := by
  refine Flow.PatternDispatch.dispatch_iff (ops := operations scope i s)
    (native_iff scope) (original scope) mode i flags ?_
  intro u reply w
  rw [Flow.Linear.runs_iff]
  exact (inquiry_effect scope i u) ▸ Iff.rfl

theorem stopped {scope i h e t} (thrown :
    Runs machine (inquiry scope i) h (.throwValue e) t) (mode flags s) :
    Runs machine (dispatch scope i s mode flags) h (.throwValue e) t :=
  .bind thrown .done

end JsProof.Test262.RegExpCopy.CopyFlow
