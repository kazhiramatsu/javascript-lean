import Test262CallerPolicySyntax
import ObjectDynamicFunction

/-!
A single text argument is passed through CreateDynamicFunction without additional parameters. The entire decoded eval or Function body must reparse as the indicated operation. Only the limited ASCII identifiers and ordinary string tokens below are admitted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallerPolicy
open JsProof.Test262.Runtime (Lexeme Tokens)
open JsProof.Values (Text)
open GeneratorMeta (ascii key str num V)
open AsyncFromSync (take finish tight textToken numberToken)
open JsProof.Objects

abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

def guardBody (name : String) := [Lexeme.word name,.dot,.word "caller",either,
  .word name,.dot,.word "caller",.dot,.word "throwTypeError",.semi]

def call (name : String) := [Lexeme.word name,.lp,.rp,.semi]

def contents : Tokens → Option Code
  | ⟨.word "return",_⟩::ts => do
    let ts ← tight ts
    if let some [] := take (call "f") ts then pure .returnF
    else
      let [] ← take (guardBody "gNonStrict") ts | none
      pure .helper
  | ts@(⟨.word "f",_⟩::_) => do
    let [] ← take (call "f") ts | none
    pure .evalF
  | ts => do
    let [] ← take ([directive,.semi] ++ call "gNonStrict") ts | none
    pure .strictCall

def decode (src : Text) := decoded src >>= contents

def identity : DynamicFunction.Action Unit Unit Text Text := fun _ s => some (.ok s,())

def Prepared (kind : SourceKind) (v : Text) : Prop :=
  match kind with
  | .function _ => DynamicFunction.Prepared identity identity () [v] (.ok ⟨[],v⟩,())
  | .directEval | .indirectEval => True

theorem prepared (kind : SourceKind) (v : Text) : Prepared kind v := by
  cases kind with
  | function => exact DynamicFunction.prepare_iff.mp rfl
  | directEval | indirectEval => trivial

structure Interior (kind : SourceKind) (src : Text) (body : Code) : Prop where
  source : Prepared kind src
  bmp : src.all WhiteLex.bmp = true
  lexical : ∃ ts, Scanned false (src.flatMap LiteralSpace.utf8) ts ∧
    contents ts = some body

theorem interior (kind : SourceKind) (ok : decode src = some body) :
    Interior kind src body := by
  obtain ⟨ts,scan,syntaxOK⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨bmp,lexed⟩ := nested scan
  exact ⟨prepared kind _,bmp,ts,lexed,syntaxOK⟩

theorem Interior.unique {k src a b} (x : Interior k src a) (y : Interior k src b) : a = b := by
  obtain ⟨t,scan,read⟩ := x.lexical
  obtain ⟨u,other,parsed⟩ := y.lexical
  cases scan.unique other
  exact Option.some.inj (read.symm.trans parsed)

def accepts : Option Code → Option SourceKind → Option Text → Bool
  | none,none,none => true
  | some code,some _,some src => decide (decode src = some code)
  | _,_,_ => false

inductive Embedded : Option Code → Option SourceKind → Option Text → Prop where
  | plain : Embedded none none none
  | nested : Interior k src code → Embedded (some code) (some k) (some src)

theorem embedded (ok : accepts code kind src = true) : Embedded code kind src := by
  cases code <;> cases kind <;> cases src <;> try cases ok
  · exact .plain
  · exact .nested (interior _ (of_decide_eq_true ok))

def Program.compiles (p : Program) := accepts p.form.code p.form.kind p.source

end JsProof.Test262.CallerPolicy
