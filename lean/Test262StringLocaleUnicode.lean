import Test262StringLocaleUnicodeRead
import Test262IteratorFragments

/-! Independent literal assertions compose at a mandatory line feed.
Every leaf consumes a nonempty sequence of complete semicolon-terminated
calls, with closed quotes and block comments. A trailing line comment
ends before the next section. The full text is part of the judgment. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringLocaleUnicode

inductive Reads : String → Program → Prop
  | leaf : StringLiteralScan.first s = some ts → parse ts = some p → p ≠ [] → Reads s p
  | join : Reads a p → Reads b q → Reads (a ++ ("\n" ++ b)) (p ++ q)

def Section (s : String) : Prop := ∃ p, Reads s p ∧ Verified p

def validate (s : String) : Bool :=
  match StringLiteralScan.first s with
  | some ts => match parse ts with
    | some p => check p
    | none => false
  | none => false

theorem checked (s : String) (ok : validate s = true) : Section s := by
  unfold validate at ok
  split at ok
  next ts tokens =>
    split at ok
    next p parsed =>
      have valid := verified ok
      exact ⟨p,.leaf tokens parsed valid.1,valid⟩
    next => cases ok
  next => cases ok

theorem Section.join {a b : String} (left : Section a) (right : Section b) :
    Section (a ++ ("\n" ++ b)) := by
  obtain ⟨p,f,hx,x⟩ := left
  obtain ⟨q,g,_,y⟩ := right
  refine ⟨_,.join f g,?_,x.append y⟩
  cases p with
  | nil => exact False.elim (hx rfl)
  | cons => intro eq;cases eq

theorem Section.join_exact {a b all : String}
    (left : Section a) (right : Section b)
    (exactText : IteratorFragments.concat a ("\n" ++ b) = all) : Section all := by
  rw [← exactText]
  exact left.join right

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ header body, effective = script strict (header ++ body) ∧
    headerOK header = true ∧ Section body

theorem pass {src header body : String} (bind : src = header ++ body)
    (comment : headerOK header = true) (valid : Section body) :
    ∀ strict, Pass strict (script strict src) :=
  fun strict => ⟨header,body,congrArg (script strict) bind,comment,valid⟩

end JsProof.Test262.StringLocaleUnicode
