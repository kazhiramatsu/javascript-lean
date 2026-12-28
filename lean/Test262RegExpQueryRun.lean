import Test262RegExpProtocolRead
import ObjectRegExpQuery

/-! Apply the ordinary RegExpBuiltinExec matcher with the same
conversion registry as the method's initial ToString. Borrowed calls
have no internal matcher unless supplied by a later extension. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpQuery
open RegExpProtocol (Instance Runner Semantics)
open Objects.RegExpCore (dispatch)
open StringCast (Registry)
open StringMatchIterator (builtinExec)

def slots : Option Instance → Objects.RegExpCore.Slots
  | none => fun _ => none
  | some i => i.context.slots

def ops (src : Option Instance) (ms : Registry) :=
  dispatch (RegExpThrow.ops ms) (slots src) builtinExec

def run : Runner := fun src ms => Objects.RegExpQuery.run (ops src ms)
def relation : Semantics := fun src ms => Objects.RegExpQuery.Executed (ops src ms)

theorem sound : RegExpProtocol.Sound run relation :=
  fun ok => Objects.RegExpQuery.run_iff.mp ok

abbrev Program := RegExpProtocol.Program
abbrev lexAll := RegExpScan.lexAll

def parse (ts : Lex.Tokens) :=
  RegExpProtocol.Parser.read .search (ts.map Lex.Token.kind)

def check := RegExpProtocol.check .search run
def Verified := RegExpProtocol.Verified .search relation

theorem verified (ok : check p = true) : Verified p :=
  RegExpProtocol.verified sound ok

end JsProof.Test262.RegExpQuery
