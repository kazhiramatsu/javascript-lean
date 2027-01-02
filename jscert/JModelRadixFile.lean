import JModelScannedProgram
import JModelRadixLoop
import JModelRadixThrows

/-!
Relate the unbounded source judgment to a scanner and the stack machine.
The concrete reader theorems additionally bind the checked byte limit
and AST to every continuation of the file.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 16000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.RadixFile
open Test262 Test262.NumberRadix

variable {strict : Bool} {src : String} {ts : NumberRadix.Tokens}

def Script := ScannedProgram.File NumberRadix.Lex.read NumberRadix.parse RadixCall.Replayed
def ScriptSource := ScannedProgram.Concrete NumberRadix.lexAll NumberRadix.parse RadixCall.Replayed

theorem file : NumberRadix.Pass strict src ↔ Script strict src :=
  ScannedProgram.file (fun _ => RadixCall.replayed)

theorem file_source {p : NumberRadix.Program}
    (lex : LexedWith NumberRadix.lexAll strict src ts) (read : NumberRadix.parse ts = some p)
    (checked : NumberRadix.check p = true) : ScriptSource strict src :=
  ScannedProgram.concrete lex read (RadixCall.replayed.mp (NumberRadix.verified.mp checked))

def AlphabetLoop := ScannedProgram.File NumberRadix.Lex.read NumberRadix.Alphabet.parse RadixLoop.Executed
def AlphabetLoopSource := ScannedProgram.Concrete NumberRadix.lexAll NumberRadix.Alphabet.parse RadixLoop.Executed

theorem alphabet : NumberRadix.Alphabet.Pass strict src ↔ AlphabetLoop strict src :=
  ScannedProgram.file (fun _ => RadixLoop.executed)

theorem alphabet_source {p : NumberRadix.Alphabet.Program}
    (lex : LexedWith NumberRadix.lexAll strict src ts) (read : NumberRadix.Alphabet.parse ts = some p)
    (checked : NumberRadix.Alphabet.check p = true) : AlphabetLoopSource strict src :=
  ScannedProgram.concrete lex read (RadixLoop.executed.mp (NumberRadix.Alphabet.verified.mp checked))

def Abrupt := ScannedProgram.File NumberRadix.Lex.read NumberRadix.Poison.parse RadixFailure.Executed
def AbruptSource := ScannedProgram.Concrete NumberRadix.lexAll NumberRadix.Poison.parse RadixFailure.Executed

theorem poison : NumberRadix.Poison.Pass strict src ↔ Abrupt strict src :=
  ScannedProgram.file (fun _ => RadixFailure.executed)

theorem poison_source {p : NumberRadix.Poison.Program}
    (lex : LexedWith NumberRadix.lexAll strict src ts) (read : NumberRadix.Poison.parse ts = some p)
    (checked : NumberRadix.Poison.check p = true) : AbruptSource strict src :=
  ScannedProgram.concrete lex read (RadixFailure.executed.mp (NumberRadix.Poison.verified.mp checked))

end JsProof.JSCert.Registered.RadixFile
