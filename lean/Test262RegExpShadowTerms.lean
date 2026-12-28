import Test262RegExpShadowRun

/-! A groups assignment accepts a literal with distinct ordinary keys.
An optional write through Object.getPrototypeOf must address the groups
object read back from the very same receiver. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpShadow.Parser
open Objects
open Values (Text)
open TypedArrayBrands (Tokens Reader)
open PrimitiveHome (key)

def label (name : String) :=
  Realm.scriptIdentifier name && !["__proto__","constructor","groups","exec","index","length","lastIndex",
    "input","flags","name","hasOwnProperty","valueOf","toString"].contains name

-- Restrict named substitutions to fields whose inherited lookup
-- cannot reach an unmodeled Object.prototype member.
def template : Text → Bool
  | 36 :: 60 :: xs => match RegExpReplace.closing xs with
    | some (key,[]) =>
      let name := String.ofList (key.map Char.ofNat)
      label name && decide (Assignments.ascii name = key)
    | _ => false
  | _ => false

theorem reference_name (yes : template tpl = true) :
    ∃ name, label name = true ∧ tpl = RegExpLookup.reference (Assignments.ascii name) ∧
      62 ∉ Assignments.ascii name := by
  unfold template at yes
  split at yes
  next xs =>
    split at yes
    next key found =>
      obtain ⟨valid,same⟩ := Bool.and_eq_true_iff.mp yes
      obtain ⟨tail,free,_⟩ := RegExpReplace.first_close found
      refine ⟨_,valid,?_⟩
      rw [of_decide_eq_true same,tail]
      exact ⟨rfl,free⟩
    next => cases yes
  next => cases yes

def fresh (used : List String) (name : String) :=
  RegExpTemplate.Parser.localName (["Array","Object","undefined"] ++ used) name

def fields : Nat → List String → Reader (List (Key × Text))
  | n+1,seen,.word name :: .colon :: .text value :: rest => do
    guard (label name && !seen.contains name)
    match rest with
    | .rc :: ts => return ([(key name,value)],ts)
    | .comma :: ts => do
      let (more,tail) ← fields n (name :: seen) ts
      return ((key name,value) :: more,tail)
    | _ => none
  | _,_,_ => none

def reference : Option String → Tokens → Option Tokens
  | none,.word "Array" :: .dot :: .word "prototype" :: .dot :: .word "groups" :: ts => some ts
  | some v,.word name :: .dot :: .word "groups" :: ts => if name = v then some ts else none
  | _,_ => none

def set (target : Option String) (ts : Tokens) : Option (Install × Tokens) := do
  let .gt :: .lc :: ts ← reference target ts | none
  let (members,.semi :: tail) ← fields ts.length [] ts | none
  if let .word "Object" :: .dot :: .word "getPrototypeOf" :: .lp :: operand := tail then
    let .rp :: .dot :: .word field :: .gt :: .text value :: .semi :: rest ←
      reference target operand | none
    guard (label field)
    return (⟨members,some (key field,value)⟩,rest)
  return (⟨members,none⟩,tail)

def permission : Lex.Tokens → Bool
  | [] => true
  | token :: rest => match token.kind with
    | .word "return" => !rest.head?.any Lex.Token.line && permission rest
    | _ => permission rest

theorem split_return :
    permission (⟨.word "return",n,false⟩ :: ⟨k,m,true⟩ :: rest) = false := rfl

end JsProof.Test262.RegExpShadow.Parser
