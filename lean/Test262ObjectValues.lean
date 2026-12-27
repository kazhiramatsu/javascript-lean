import ObjectModel

/-! The shared representation of primitive literals, intrinsic keys
and an ordinary heap with no extra host state. -/
namespace JsProof.Test262.GeneratorMeta
open Values Objects

abbrev V := Objects.Value
abbrev Store := Heap Unit

def ascii (s : String) : Text := (bytes s).map Char.toNat
def key (s : String) := Key.string (ascii s)
def tag := Key.symbol 0
def str (s : String) : V := .primitive (.text (ascii s))
def num (n : Nat) : V := .primitive (.number (.ofNat n))
def flag (b : Bool) : V := .primitive (.flag b)

end JsProof.Test262.GeneratorMeta
