import Test262RegExpCodePointCompile
import Test262RegExpSetStatements

/-! RegExpSetSite supplies allocation, flag slots, method lookup,
ToString, dynamic RegExpExec and sequential execution. Both machines
return the successful match array's actual identity or null. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpCodePoint
open Objects
open Values (Text)
open StringScripts (World State)
open RegExpSteps (ops)
open RegExpCore (AnswerId)

def accepts : Rule → Text → Bool
  | .full p => RegExpUnicode.allowed p
  | .folding _ => Objects.RegExpFold.supported

def run : Rule → World → ObjectId → Text → Option (Outcome State AnswerId)
  | .full p,h,i,s => RegExpUnicode.run .ecma2025 ops p h i s
  | .folding q,h,i,s => Objects.RegExpFold.run ops q.rule h i s

def Executed : Rule → World → ObjectId → Text → Outcome State AnswerId → Prop
  | .full p,h,i,s,r => RegExpUnicode.Executed .ecma2025 ops p h i s r
  | .folding q,h,i,s,r => Objects.RegExpFold.Executed ops q.rule h i s r

theorem run_iff : run p h i s = some out ↔ Executed p h i s out := by
  cases p with
  | full => exact RegExpUnicode.run_iff
  | folding => exact Objects.RegExpFold.run_iff

def language : RegExpSetSite.Language Rule where
  compile := compile
  accepts := accepts
  run := run
  Executed := Executed
  checked := run_iff

abbrev Program := RegExpSetSite.Program
abbrev lexAll := RegExpSetScan.lexAll
def parse := RegExpSetSite.parse language
def check := RegExpSetSite.check language
def Verified := RegExpSetSite.Verified language

theorem verified (ok : check c = true) : Verified c := RegExpSetSite.verified ok

end JsProof.Test262.RegExpCodePoint
