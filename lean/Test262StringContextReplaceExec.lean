import Test262StringPatternTemplateCall
import ObjectRegExpContextEntry
import Test262RegExpContextPattern

/-! Keep the literal's flags, capture count and ordinary object
layout in the established replacement realm. Resolve exec through
the context-sensitive slot, including numbered backreferences.
The layout header alone cannot select a matcher. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 27000
set_option maxHeartbeats 2100000
namespace JsProof.Test262.StringContextReplace
open Objects
open Values (Text)
open StringScripts (World State operations)
open RegExpProtocol (Instance)
open Objects.RegExpContext (Rule)
open JsProof.Test262.RegExpContext (Literal)
open StringMatchIterator (builtinExec)

def header (p : Literal) : RegExpSyntax.Literal := ⟨p.rule.header,p.flags⟩

def slots (r : Instance) (p : Rule) : Objects.RegExpContext.Entry.Slots :=
  fun i => if i = r.context.id then some p else none

def machine (r : Instance) : Objects.RegExpUnit.Ops State :=
  {RegExpThrow.ops [] with
    strings := operations
    getter := StringFlags.getter (RegExpMatches.scope (some r))}

def dispatch (r : Instance) (p : Rule) :=
  Objects.RegExpContext.Entry.dispatch (machine r) (slots r p) builtinExec

def ops (r : Instance) (p : Rule) : StringPatternReplace.Ops :=
  {RegExpMatches.ops (some r) [] with exec := dispatch r p}

theorem chosen (r : Instance) (p : Rule) : slots r p r.context.id = some p := by
  unfold slots
  rw [ite_eq_left rfl]

theorem executed {r : Instance} {p : Rule}
    (read : RegExpExec.Read (ops r p).exec h r.context.id RegExpExec.execKey
      (.normal (.object builtinExec),t)) :
    RegExpExec.Executes (ops r p).exec h r.context.id s out ↔
    Objects.RegExpContext.Executed (machine r) p t r.context.id s out :=
  Objects.RegExpContext.Entry.executes read (chosen r p)

end JsProof.Test262.StringContextReplace
