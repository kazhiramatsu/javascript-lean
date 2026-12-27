import Test262StringMatchIteratorRealm
import ObjectStringRegExpIteration

/-! Pristine RegExp.prototype[@@matchAll] uses the internal pattern
of its branded input and the flags string read from the same object.
It creates a separate global matcher and transfers the numeric lastIndex.
All subsequent iteration state is private to that matcher. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.StringMatchIterator
open Objects
open Values (Text)
open PrimitiveHome (key)
open Strings.MatchCreation (Input)
open Strings.RegExpIteration (Cursor)
open StringMatchCreation (flags Created)
open StringFlags (getter create)

def copy := create first.2 flags

def matcher (s : Text) (arg : Input) : Created :=
  ⟨copy.1,s,(original s arg).source,copy.2⟩

structure Cloned (s : Text) (arg : Input) (x : Created) : Prop where
  dispatch : Get (getter first.2.scope) first.2.heap first.1 StringFlags.matchingKey
    (.object first.1) 3 (.normal (.object StringFlags.matchAll),first.2.heap)
  text : Strings.Coerced (StringFlags.ops first.2.scope).strings first.2.heap
    (.primitive (.text s)) .string StringScripts.codec.asText (.normal s,first.2.heap)
  species : Selected
  source : x.source = (original s arg).source
  fresh : StringMatchCreation.Allocated arg first.2 x
  distinct : x.id ≠ first.1
  previous : Get (getter x.realm.scope) x.realm.heap first.1 (key "lastIndex")
    (.object first.1) 3 (.normal (.primitive (.number .posZero)),x.realm.heap)
  offset : ArraySearch.toLength (ArraySearch.truncate .posZero) = 0
  assigned : Objects.Set (getter x.realm.scope) x.realm.heap x.id (key "lastIndex")
    (.primitive (.number (Cursor.ready 0).lastIndex)) (.object x.id) 3
    (.normal true,x.realm.heap)
  global : flags.contains 103 = true
  unicode : (flags.contains 117 || flags.contains 118) = false
  execution : Get (getter x.realm.scope) x.realm.heap x.id (key "exec") (.object x.id) 3
    (.normal (.object builtinExec),x.realm.heap)

theorem cloned {s : Text} (ok : Strings.allowed s = true) (arg : Input) :
    Cloned s arg (matcher s arg) :=
  ⟨StringMatchCreation.method_iff.mp (lookup s arg),
    Strings.coerce_iff.mp (Strings.MatchCreation.primitive ok ..),
    selected,rfl,StringMatchCreation.allocated first.2 s arg,
    (show 40 ≠ 39 by decide),get_iff.mpr rfl,
    (by rw [ArraySearch.trunc_special.2.1]; rfl),set_iff.mpr rfl,rfl,rfl,get_iff.mpr rfl⟩

end JsProof.Test262.StringMatchIterator
