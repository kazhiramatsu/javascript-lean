import Test262TypedLocaleResizeReceiver

/-!
A projection of the two prototype own data properties used in the
modified-method loops. The saved pair precedes all user installations.
Each replacement writes the Number property before the BigInt property,
and the saved pair can be restored after any number of turns.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedLocaleResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorStable (Mutation Setup)
open IteratorRegrow (Views)
open IteratorResize.Read (nat name width)
open KeyedTable.Read (take Reader Atom)
open TypedArrays.Locale (Ran from_pieces)
open ArrayJoin (render Picks)
open TypedLocaleFormat.Literal (ReadsSeparator reads textValue)
open IteratorResizeCallback (emitted atIndex cells concrete projected)
open Resizable (Block)

namespace Realm

def call : Calls Unit := fun _ _ _ h => (.typeError,h)
def proto (fn : ObjectId) := ({} : Object).put TypedLocale.methodKey (.data (.object fn) true false true)
def pair (numId bigId : ObjectId) : Heap Unit :=
  ⟨[proto numId,proto bigId],()⟩

-- The projected heap stores the two prototype nodes. Callable identities
-- are opaque, and no operation here inspects a function's own properties.
def current (numId bigId : ObjectId) (big : Bool) := if big then bigId else numId
def site (big : Bool) : ObjectId := if big then 1 else 0

structure Writes (a b c d : ObjectId) : Prop where
  number : Objects.set call (pair a b) 0 TypedLocale.methodKey (.object c) (.object 0) 1 =
    some (.normal true,pair c b)
  bigint : Objects.set call (pair c b) 1 TypedLocale.methodKey (.object d) (.object 1) 1 =
    some (.normal true,pair c d)

theorem writes (a b c d : ObjectId) : Writes a b c d := ⟨rfl,rfl⟩

def Selected (numId bigId : ObjectId) (big : Bool) (self : V) :=
  Objects.get call (pair numId bigId) (site big) TypedLocale.methodKey self 1 =
    some (.normal (.object (current numId bigId big)),pair numId bigId)

theorem selected (a b : ObjectId) (big : Bool) (self : V) :
    Selected a b big self := by cases big <;> rfl

def saved := 2
def other := 3
def fresh (turn : Nat) := 4 + 2*turn

structure Installs (strict : Bool) (locale : Locale) (turn : Nat) : Prop where
  original : ∀ big, Selected saved other big (.object (site big))
  replaces : ∀ a b, Writes a b (fresh turn) (fresh turn+1)
  restores : Writes (fresh turn) (fresh turn+1) saved other
  invoked : ∀ p e le b seen n args, let v := emitted (format e).big n
    Selected (fresh turn) (fresh turn+1) (format e).big v ∧ Receives strict v ∧
    (ops p e le b locale).invoke (frame seen) v args =
      some (.normal (textValue (locale.format v)),frame (seen+1))

theorem installs (strict : Bool) (locale : Locale) (turn : Nat) : Installs strict locale turn :=
  ⟨fun _ => selected _ _ _ _,fun _ _ => writes _ _ _ _,writes _ _ _ _,
    fun _ _ _ _ _ _ _ => ⟨selected _ _ _ _,invoke _ _ _ _ _ _ _ _ _⟩⟩

end Realm
end JsProof.Test262.TypedLocaleResize
