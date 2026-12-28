import Test262RelationCodeSyntax

/-!
Nested text is parsed after string-literal decoding. Whitespace includes NBSP and U+2028/U+2029. No statement separator is inserted before a relational operator or between that operator and its right operand. The two keywords and constructor names must consume complete identifier tokens.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RelationCode
open Values (Text Datum Number)
open RelationOrder (Statement Operator Binary Body Term Atom Store V key units read write)

namespace Inner
open RelationOrder.Read (literal)

/-- ES2025 white space and line terminators for the decoded inner expression. -/
def space (x : Nat) : Bool :=
  x == 9 || x == 11 || x == 12 || x == 32 || x == 160 || x == 65279 ||
    x == 5760 || (8192 ≤ x && x ≤ 8202) || x == 8239 || x == 8287 || x == 12288 ||
    x == 10 || x == 13 || x == 8232 || x == 8233

def skip : Text → Text
  | [] => []
  | x::xs => if space x then skip xs else x::xs

theorem whitespace {ws : Text} (all : ∀ x ∈ ws, space x = true) (more : Text) :
    skip (ws ++ more) = skip more := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append,skip,ite_eq_left (all x (.head _))]
    exact ih (fun y hy => all y (.tail _ hy))

def literalKey (acc : Text) : Text → Option (Atom × Text)
  | [] => none
  | 39::rest => do
    let text := acc.reverse
    guard (RelationOrder.display text).isSome
    pure (.literal (.text text),rest)
  | x::rest => literalKey (x::acc) rest

def start : Text → Option (Atom × Text)
  | 40::123::125::41::rest => some (.fresh none,rest)
  | 39::rest => literalKey [] rest
  | _ => none

def separator : Text → Option Text
  | [] => none
  | x::xs => if space x then some (skip xs) else none

def op : Text → Option (Operator × Text)
  | 105::110::115::116::97::110::99::101::111::102::t => do pure (.instanceOf,← separator t)
  | 105::110::t => do pure (.member,← separator t)
  | _ => none

def name : Text → Option String
  | 78::117::109::98::101::114::t => if (skip t).isEmpty then some "Number" else none
  | 79::98::106::101::99::116::t => if (skip t).isEmpty then some "Object" else none
  | _ => none

def parseEval (source : Text) : Option Binary := do
  let (left,t) ← start (skip source)
  let (operator,t) ← op (← separator t)
  pure ⟨.atom left,operator,.atom (.name (← name t))⟩

theorem parseEval_iff {source : Text} {b : Binary} :
    parseEval source = some b ↔
      ∃ left t sep operator rest id, start (skip source) = some (left,t) ∧
        separator t = some sep ∧ op sep = some (operator,rest) ∧ name rest = some id ∧
        b = ⟨.atom left,operator,.atom (.name id)⟩ := by
  constructor
  · intro result
    obtain ⟨⟨left,t⟩,first,r⟩ := Objects.Assign.bind_some_iff.mp result
    obtain ⟨sep,space,r⟩ := Objects.Assign.bind_some_iff.mp r
    obtain ⟨⟨operator,rest⟩,middle,r⟩ := Objects.Assign.bind_some_iff.mp r
    obtain ⟨id,last,e⟩ := Objects.Assign.bind_some_iff.mp r
    cases e
    exact ⟨left,t,sep,operator,rest,id,first,space,middle,last,rfl⟩
  · rintro ⟨left,t,sep,operator,rest,id,first,space,middle,last,rfl⟩
    simp only [parseEval,first,space,middle,last,Option.bind_eq_bind,Option.bind_some,pure]

def endBody : Tokens → Bool
  | [] | [.standard ⟨.semi,_⟩] => true
  | _ => false

def parseBody (arg : Bool) (s : Text) : Option Body := do
  guard (s.all fun n => n < 128)
  let t ← ComputedReserved.scan s.length true (s.map Char.ofNat)
  if t.isEmpty && !arg then pure .empty
  else
    let t ← ComputedReserved.Read.take [.word "this",.dot] t
    let (field,t) ← RelationOrder.Read.word t
    let t ← ComputedReserved.Read.take [.eq] t
    if arg then
      guard (field = "name")
      let t ← ComputedReserved.Read.take [.word "name"] t
      guard (endBody t)
      pure .param
    else
      guard (field = "name" ∨ field = "prop")
      let (value,t) ← literal t
      guard (endBody t)
      pure (.field field value)

def compile : Creation → Option Body
  | .construct | .call [] => some .empty
  | .call [body] => parseBody false body
  | .call [param,body] => if param = units "name" then parseBody true body else none
  | _ => none

end Inner

end JsProof.Test262.RelationCode
