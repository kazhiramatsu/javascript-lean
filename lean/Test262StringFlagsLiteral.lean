import Test262StringFlagsScan
import Test262StringFlagsRun

/-! Every accepted flag is a letter from the intrinsic accessor table,
without duplicates. The u and v modes cannot be combined. Only a dot
or one ASCII letter or digit can be the pattern body. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.StringFlags.Parser
open TypedArrayBrands (Reader Tokens)
open Objects
open RegExpFlags (Flag)
open BigIntMethod.Parser (blockEnd)

theorem from_table {fs : List Flag} (hit : fs.any (fun f => f.unit == c) = true) :
    ∃ f : Flag, f.unit = c := by
  induction fs with
  | nil => cases hit
  | cons f fs ih =>
    cases use : f.unit == c with
    | true => exact ⟨f,Nat.eq_of_beq_eq_true use⟩
    | false =>
      rw [List.any_cons] at hit
      rw [use] at hit
      exact ih hit

inductive Unique : Values.Text → Prop where
  | nil : Unique []
  | cons : (∃ f : Flag, f.unit = c) → cs.contains c = false → Unique cs → Unique (c :: cs)

theorem unique (hit : legal codes = true) : Unique codes := by
  induction codes with
  | nil => exact .nil
  | cons c cs ih =>
    rw [legal,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true'] at hit
    exact .cons (from_table hit.1.1) hit.1.2 (ih hit.2)

def token : Reader Literal
  | .word token :: rest => do
    let '/' :: body :: suffix := bytes token | none
    let rx := Literal.mk body.toNat (suffix.map Char.toNat)
    guard rx.valid
    return (rx,rest)
  | _ => none

def data : Reader Attribute
  | .word "value" :: .colon :: xs => do
    let (d,rest) ← BoxedMethod.Parser.literal xs
    match rest with
    | .comma :: .word "writable" :: .colon :: .word "true" :: .comma ::
        .word "configurable" :: .colon :: .word "true" :: more => return (.data d true,more)
    | _ => return (.data d false,rest)
  | .word "get" :: xs => do
    let .lp :: .rp :: .lc :: tail := (match xs with
      | .colon :: .word "function" :: ys => ys
      | ys => ys) | none
    if let some rest := StringHook.Parser.thrower tail then return (.getter .error,rest)
    let .word "return" :: rest := tail | none
    let (d,endOf) ← BoxedMethod.Parser.literal rest
    return (.getter (.fixed d),← blockEnd endOf)
  | _ => none

def closeDescriptor : Tokens → Option Tokens
  | .comma :: .rc :: .rp :: .semi :: xs | .rc :: .rp :: .semi :: xs => some xs
  | _ => none

def change (name : Option String) : Reader Change := fun ts => do
  if let some id := name then
    if let some ((hook,body),tail) := StringHook.Parser.poison id ts then
      guard (hook = .matchAll ∨ hook = .replace ∨ hook = .matching)
      let key := Key.symbol hook.id
      match body with
      | .getter => return (.define key (.getter .error),tail)
      | .throwing => return (.assignThrow key,tail)
      | _ => none
  let .word "Object" :: .dot :: .word "defineProperty" :: .lp :: xs := ts | none
  let rest ← match name,xs with
    | none,.word "RegExp" :: .dot :: .word "prototype" :: rest => some rest
    | some id,.word target :: rest => if target = id then some rest else none
    | _,_ => none
  let .comma :: .text key :: .comma :: .lc :: more := rest | none
  guard (key = Assignments.ascii "flags")
  let (attr,tail) ← data more
  return (.define Strings.Protocol.flags attr,← closeDescriptor tail)

end JsProof.Test262.StringFlags.Parser
