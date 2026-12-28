import Test262RegExpQuery
import ObjectRegExpMatches

/-! Reuse the literal matcher, primitive conversion registry and the
ordinary inherited flag accessors of the fresh protocol realm. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpMatches
open RegExpProtocol (Instance Runner Semantics)
open StringCast (Registry)
open StringScripts (State)

def scope : Option Instance → StringFlags.Scope
  | none => {}
  | some i => {slots := [(i.context.id,i.flags)]}

def ops (src : Option Instance) (ms : Registry) : Objects.RegExpMatches.Ops State where
  exec := {RegExpQuery.ops src ms with getter := StringFlags.getter (scope src)}
  flagsGetter := StringFlags.accessor
  arrayPrototype := RegExpSteps.ops.arrayPrototype
  budget := fun s => s.length + 3

def run : Runner := fun src ms => Objects.RegExpMatches.run (ops src ms)
def relation : Semantics := fun src ms => Objects.RegExpMatches.Executed (ops src ms)

theorem sound : RegExpProtocol.Sound run relation :=
  fun ok => Objects.RegExpMatches.run_iff.mp ok

abbrev Program := RegExpProtocol.Program
abbrev lexAll := RegExpScan.lexAll

def parse (ts : Lex.Tokens) :=
  RegExpProtocol.Parser.read .matches (ts.map Lex.Token.kind)

def check := RegExpProtocol.check .matches run
def Verified := RegExpProtocol.Verified .matches relation

theorem verified (ok : check p = true) : Verified p :=
  RegExpProtocol.verified sound ok

end JsProof.Test262.RegExpMatches
