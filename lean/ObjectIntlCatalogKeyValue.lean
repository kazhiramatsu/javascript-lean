import ObjectIntlCatalogKeyRealm
import Test262Reflexivity

/-!
The default-hint conversion in a diagnostic argument precedes
the thunk. An empty object reaches Object.prototype.toString, and
an empty array reaches Array.prototype.toString and join with the
original receiver. For both objects valueOf returns this.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Catalogue.Keys
set_option exponentiation.threshold 4096
open Values (Number Text)
open Options (ascii)

inductive Atom where
  | absent | nil | off | on | nan | zero | pi | integer | record | array
  deriving Repr, Lean.ToExpr

def Atom.value : Atom → Value
  | .absent => .undef
  | .nil => .primitive .null
  | .off => .primitive (.flag false)
  | .on => .primitive (.flag true)
  | .nan => .primitive (.number .nan)
  | .zero => .primitive (.number .posZero)
  | .pi => .primitive (.number Keys.pi)
  | .integer => .primitive (.big 123)
  | .record => .object 3
  | .array => .object 7

def Atom.spelling : Atom → Text
  | .absent => ascii "undefined"
  | .nil => ascii "null"
  | .off => ascii "false"
  | .on => ascii "true"
  | .nan => ascii "NaN"
  | .zero => ascii "0"
  | .pi => ascii "3.141592653589793"
  | .integer => ascii "123"
  | .record => ascii "[object Object]"
  | .array => []

def withTail (tail : List Object) : Memory := ⟨root.nodes ++ tail,()⟩

def appends (h : Memory) (v : Value) (s : Text) : Prop :=
  ∃ p, Conversion.Exotic.Converts convert 1 h none v (.normal p,h) ∧
    codec.asText p = some (.normal s) ∧ Strings.allowed (ascii "key: " ++ s) = true

def native (a : Atom) :=
  match a with
  | .record | .array => Value.primitive (.text a.spelling)
  | _ => a.value

theorem message (a : Atom) (os : List Object) :
    Conversion.Exotic.Converts convert 1 (withTail os) none a.value (.normal (native a),withTail os) :=
  Conversion.Exotic.run_iff.mp (by cases a <;> rfl)

theorem key (a : Atom) (os : List Object) :
    Conversion.Exotic.Converts convert 1 (withTail os) (some .string) a.value
      (.normal (native a),withTail os) :=
  Conversion.Exotic.run_iff.mp (by cases a <;> rfl)

theorem executedJoin (os : List Object) :
    ArrayJoin.Executes joinOps (withTail os) (.object 7) .undef (.normal [],withTail os) 0 :=
  .ready (p:=⟨7,0,[44]⟩) rfl (.done (Nat.lt_irrefl 0))

theorem described (os : List Object) :
    Tagging.Describes Relative.tag (withTail os) (.object 3)
      (.normal (.primitive (.text Atom.record.spelling)),withTail os) :=
  Tagging.sound rfl

end JsProof.Objects.Intl.Catalogue.Keys
