import Test262StringPointBulkSyntax

/-! The script may interleave ordinary assertions and complete push
loops. A loop is assembled only when the counter, fresh binding,
predecrement, body, closing brace and application all match. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 3100000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.StringPointBulk
open Objects
open Values (Text Number Datum)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State getter)
open PrimitiveHome (key)
open Objects.Compound.Power (Engine Inputs ExactAt)
open Assign (indexKey lengthKey)

def same : Tokens → Option Item
  | [.word "fromCodePoint",.dot,.word "length",.comma,.decimal n,.rp,.semi] =>
    if safe n then some (.execute (.arity n)) else none
  | [.word "fromCodePoint",.dot,.word "name",.comma,.text s,.rp,.semi] =>
    some (.execute (.name s))
  | [.word "propertyIsEnumerable",.lp,.text x,.rp,.comma,.word b,.rp,.semi] => do
    guard (x = Assignments.ascii method)
    match b with
    | "true" => return .execute (.enumerable true)
    | "false" => return .execute (.enumerable false)
    | _ => none
  | .word "fromCodePoint" :: .lp :: ts => do
    let (xs,[.comma,.text expected,.rp,.semi]) ← params 32 ts | none
    return .execute (.direct xs (.text expected))
  | _ => none

def statement : Tokens → Option Item
  | [] => some .trivia
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "String" :: .dot :: ts =>
    same ts
  | .word "assert" :: .dot :: .word "throws" :: .lp :: .word "RangeError" :: .comma ::
    .word "function" :: .lp :: .rp :: .lc :: .word "String" :: .dot ::
    .word "fromCodePoint" :: .lp :: ts => do
    let (xs,[.semi,.rc,.rp,.semi]) ← params 32 ts | none
    return .execute (.direct xs .rangeError)
  | [.word "var",.word "counter",.gt,.word "Math",.dot,.word "pow",.lp,.decimal 2,.comma,
      .decimal 15,.rp,.word "*",.decimal 3,.word "/",.decimal 2,.semi] => some .counter
  | [.word "var",.word "result",.gt,.lb,.rb,.semi] => some .empty
  | [.word "while",.lp,.word "--",.word "counter",.word ">=",.decimal 0,.rp,.lc] => some .test
  | .word "result" :: .dot :: .word "push" :: .lp :: ts => do
    let (f,[.rp,.semi]) ← point ts | none
    return .push f
  | [.rc] => some .endWhile
  | [.word "String",.dot,.word "fromCodePoint",.dot,.word "apply",.lp,.word "null",
      .comma,.word "result",.rp,.semi] => some .invoke
  | _ => none

def line (s : String) : Option Item := do statement (← lex s)

def chunks (s : String) : Option (Array (String × Item)) := do
  let mut out := #[]
  for row in s.splitOn "\n" do
    out := out.push (row,← line row)
  return out

def assemble (rev : List Command) : Program → Option (List Command)
  | [] => if rev.isEmpty then none else some rev.reverse
  | .execute c :: rest => assemble (c :: rev) rest
  | .counter :: .empty :: .test :: .push x :: .endWhile :: .invoke :: rest =>
    assemble (.bulk x :: rev) rest
  | _ => none

def produced (items : Program) := assemble [] (items.filter fun i => match i with
  | .trivia => false
  | _ => true)

def check (items : Program) := (produced items).any all

def Verified (items : Program) : Prop :=
  ∃ steps, produced items = some steps ∧
    ∀ engine cap, ExactAt engine 2 15 → count ≤ cap → Executed engine cap steps

theorem verified (ok : check items = true) : Verified items := by
  unfold check at ok
  cases hit : produced items with
  | none => rw [hit] at ok; cases ok
  | some cs =>
    rw [hit] at ok
    exact ⟨cs,hit,fun _ _ => executed ok⟩

end JsProof.Test262.StringPointBulk
