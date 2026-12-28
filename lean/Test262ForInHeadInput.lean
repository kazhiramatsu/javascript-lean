import Test262ForInHeadSetter
import Test262ForInOrderSetup

/-!
Head evaluation distinguishes an acquired empty iterator from
a null expression, which causes a break before any iterator is obtained.
The comma case admits only a side-effect-free literal on the left.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForInHead
open JsProof.Values (Text)
open ForOf.Lexical (Atom Memory Answer globals load num destructured readVar)
open GeneratorMeta (ascii str)
open ForInScope (enumerate singleton)

inductive Subject where
  | literal (name : Text) (v : Atom)
  | comma (before : Atom) (name : Text) (v : Atom)
  | created
  | empty
  | null
  deriving Lean.ToExpr

inductive Enumeration where
  | stop
  | keys (names : List Text)
  deriving DecidableEq

def simple (n : Text) (v : Atom) := (singleton n v).map Enumeration.keys

def fresh : GeneratorMeta.Store := ⟨[{}],()⟩

def prepared := ForInOrder.write fresh (ascii "key") (num 1)

def acquire : Subject → Option Enumeration
  | .literal n v | .comma _ n v => simple n v
  | .created => do
    let h ← prepared
    pure (.keys (← enumerate h 3))
  | .empty => (enumerate ⟨[{prototype := some 1},{}],()⟩ 3).map Enumeration.keys
  | .null => some .stop

theorem literal (n : Text) (v : Atom) : acquire (.literal n v) = some (.keys [n]) := by
  change (singleton n v).map Enumeration.keys = _
  rw [ForInScope.sole]
  rfl

theorem discard (left : Atom) (n : Text) (v : Atom) :
    acquire (.comma left n v) = some (.keys [n]) := literal n v

theorem created : acquire .created = some (.keys [ascii "key"]) := rfl

theorem no_keys : acquire .empty = some (.keys []) ∧ acquire .null = some .stop :=
  ⟨rfl,rfl⟩

theorem never_pulls {t} (ok : acquire t = some .stop) : t = .null := by
  cases t with
  | literal => rw [literal] at ok; cases ok
  | comma => rw [discard] at ok; cases ok
  | created => rw [created] at ok; cases ok
  | empty => rw [no_keys.1] at ok; cases ok
  | null => rfl

end JsProof.Test262.ForInHead
