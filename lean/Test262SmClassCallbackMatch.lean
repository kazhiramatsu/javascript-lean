import Test262SmClassCallbackRead
import Test262RegExpCursorRealm
import ObjectRegExpReplacement
import ObjectRegExpReplaceScan

/-!
The original regex is a single non-global atom. Execute its intrinsic exec on a fresh object, extract the match array through Get and prepare the callback parameters.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassCallback
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)

open Assign (lengthKey indexKey)

open FunctionNew (Store deny)
open SmClassDirect (blocked classOps Continuation)
open SmSuperSpread (cls number)
open SmClassEnvironments (throws)

open RegExpCursor (create initial)
open RegExpReplace (parameters Extracted extract_iff scan_iff)

def subject : Text := [97]
def material : RegExpReplace.Material := ⟨subject,0,[],.undef⟩
def params := parameters subject material
def args : List V := [.primitive (.text subject),num 0,.primitive (.text subject)]

theorem arguments : params = args := rfl

def literal : RegExpSyntax.Literal := (RegExpSyntax.literal "/a/").get rfl
def matcher := (create literal initial).1
def start := (create literal initial).2
def code := matcher.library
def request := RegExpMatches.request matcher.id subject literal.flags
def record := (RegExpExec.run code start matcher.id subject).get rfl
def result := record.2
def index := start.nodes.length

structure Matched : Prop where
  parsed : RegExpSyntax.literal "/a/" = some literal
  allocated : initial.node matcher.id = none ∧ start.node matcher.id = some StringFlags.literal ∧
    matcher.code = literal.code
  flags : literal.flags = []
  unique : RegExpExec.Executes code start matcher.id subject (.normal (some index),result)
  single : RegExpReplace.Scanned code request 1 start (.normal [index],result)
  observations : Extracted code 0 1 index result (.normal material,result)
  exactArgs : params = args

set_option maxHeartbeats 2000000 in
theorem matched : Matched := by
  have hit : RegExpExec.Executes code start matcher.id subject (.normal (some index),result) :=
    RegExpExec.run_iff.mp rfl
  exact ⟨rfl,RegExpCursor.allocated literal initial,rfl,hit,
    scan_iff.mp (RegExpReplace.single rfl hit),extract_iff.mp rfl,arguments⟩

end JsProof.Test262.SmClassCallback
