import Test262EditLex

/-! Explicit byte offsets and scanner fuel. Each width is checked
against its exact source chunk, keeping subsequent reductions small. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.ArrayScan

def initial (n : Nat) (s : String) := scan 0 false [] n (bytes s)

def continuation (offset fuel : Nat) (s : String) : Option Lex.Tokens :=
  match bytes s with
  | [] => some []
  | c :: cs =>
    if c = '\n' ∨ c = '\r' then scan offset false [] fuel (c :: cs)
    else none

theorem first_width {a : String} {m : Nat} {ts : Option Lex.Tokens}
    (size : a.utf8ByteSize = m) (left : initial m a = ts) : first a = ts := by
  rw [first,size]
  exact left

theorem second_continuation (a b : String) :
    second a b = continuation a.utf8ByteSize b.utf8ByteSize b := by
  unfold second continuation
  cases bytes b <;> rfl

theorem second_offset {a b : String} {m n : Nat} {ts : Option Lex.Tokens}
    (size : a.utf8ByteSize = m) (width : b.utf8ByteSize = n)
    (right : continuation m n b = ts) : second a b = ts := by
  rw [second_continuation,size,width,right]

end JsProof.Test262.ArrayScan
