import Test262RegExpSubclassCuts
import Test262RegExpSubclassCall

/-! One successful assertion sequence per sample. The diagnostic
template consumes ordinary strings and an exact small counter. It
never coerces the regular expression. In particular the computed
result does not use the expected output as an argument. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpSubclass
open Values (Text Number)
open RegExpTemplate (text)
open StringScripts (World)
open Objects

def ascii (s : String) := (bytes s).map Char.toNat

def caption (n : Nat) (r : Row) (callback : Bool) : Option Text := do
  let k ← NumberText.render (Number.ofNat n)
  let mark := if callback then ", () => '" else ", '"
  return ascii "sample " ++ k ++ ascii ": '" ++ r.subject ++ ascii "'.replaceAll(/" ++ r.pattern ++ [47] ++ r.flags ++ ascii mark ++ r.replacement ++ ascii "')"

def fields (r : Row) :=
  Strings.allowed r.subject && Strings.allowed r.replacement && Strings.allowed r.expected

def valid (r : Row) (n : Nat) :=
  fields r && decide (n+1 ≤ 9007199254740991)

def Observed (n expectedCalls : Nat) (r : Row) (callback : Bool) (s : Text) (t : World) :=
  ∃ msg, caption n r callback = some msg ∧ Strings.allowed msg = true ∧
    t.extra.ticks.length = expectedCalls ∧ s = r.expected

theorem expected_unused (n : Nat) (r : Row) (expected : Text) (callback : Bool) :
    caption n {r with expected := expected} callback = caption n r callback := rfl

end JsProof.Test262.RegExpSubclass
