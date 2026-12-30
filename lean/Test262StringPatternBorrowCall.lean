import Test262StringPatternBorrowInput
import Test262StringCallArgument
import Test262StringReplaceLibrary

/-! The lookup occurs before argument evaluation. Saved expressions
use their symbol method with the original receiver. Boolean arguments
come either directly or from closed, immediately invoked functions.
Primitive replacements use the existing single-string algorithm. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
namespace JsProof.Test262.StringPatternBorrow
open Objects
open Values (Text Datum)
open StringScripts (World operations)

inductive Argument where
  | saved
  | bool (d call : Bool)
  deriving Lean.ToExpr

def Argument.pattern : Argument → StringPattern.Pattern
  | .saved => .localVar
  | .bool b _ => .primitive (.flag b)

def Evaluated (h : World) : Argument → Prop
  | .saved => True
  | .bool b false => (StringCalls.Input.plain (.simple (.atom (.datum (.flag b))))).eval h =
      some (.primitive (.flag b),h)
  | .bool b true => (StringCalls.Input.immediate (some (.flag b))).eval h =
      some (.primitive (.flag b),h)

theorem evaluated (h : World) (a : Argument) : Evaluated h a := by
  cases a with
  | saved => trivial
  | bool b now => cases now <;> rfl

inductive Arguments where
  | pattern (a : Argument)
  | replace (d e : Datum)
  deriving Lean.ToExpr

def app (s : Text) (d e : Datum) : StringReplace.Application :=
  ⟨.once,.value (.text s),.value d,.value e⟩

def invoke (f : Frame) (h : World) : Method → Arguments → Option (Objects.Value × World)
  | .pattern m,.pattern a => do
    let (.normal v,t) ← StringPattern.perform m f.prior h f.receiver a.pattern | none
    return (v,t)
  | .replace,.replace d e => do
    let (.normal s,t) ← Strings.toText operations h f.receiver | none
    let u ← StringReplace.Application.run [] (app s d e)
    return (.primitive (.text u),t)
  | _,_ => none

inductive Invoked (f : Frame) (h : World) :
    Method → Arguments → Objects.Value → World → Prop where
  | pattern : Evaluated h a →
      StringPattern.Performed m f.prior h f.receiver a.pattern (.normal v,t) →
      Invoked f h (.pattern m) (.pattern a) v t
  | replace : StringPattern.Converted h f.receiver s t →
      StringReplace.Applied [] (app s d e) u →
      Invoked f h .replace (.replace d e) (.primitive (.text u)) t

theorem invoked (ok : invoke f h m args = some (v,t)) : Invoked f h m args v t := by
  cases m <;> cases args <;> first | cases ok | rw [invoke] at ok
  · obtain ⟨⟨c,u⟩,ran,done⟩ := Assign.bind_some_iff.mp ok
    cases c <;> cases done
    exact .pattern (evaluated ..) (StringPattern.performed ran)
  · obtain ⟨⟨c,u⟩,read,rest⟩ := Assign.bind_some_iff.mp ok
    cases c with
    | normal =>
      obtain ⟨_,out,done⟩ := Assign.bind_some_iff.mp rest
      cases done
      exact .replace (Strings.coerce_iff.mp read) (StringReplace.applied out)
    | _ => cases rest

end JsProof.Test262.StringPatternBorrow
