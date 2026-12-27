import Test262RegExpIteratorRealm
import ObjectStringExpression

/-! ECMA-262 (2025) §22.2.6.9. This direct call on a branded fresh
literal takes a string argument and fresh default species. The matcher
receives the original pattern, its observed flags and numeric lastIndex.
A non-global literal is permitted by this particular method. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.RegExpIterator
open Objects
open Values (Text)
open PrimitiveHome (key)
open StringFlags (getter ops)
open Strings.Composition (text)

structure Capture where
  id : ObjectId
  realm : StringFlags.Realm
  pattern : Pattern
  subject : Text
  global : Bool
  unicode : Bool

def clone (p : Pattern) (s : Text) (g : Bool) : Capture :=
  ⟨(matcher g).1,(matcher g).2,p,s,g,false⟩

structure Cloned (p : Pattern) (s : Text) (g : Bool) (x : Capture) : Prop where
  literal : Allocated initial g (original g)
  selected : Selected g (original g).1 (original g).2
  subject : Strings.Coerced (ops (original g).2.scope).strings (original g).2.heap
    (text s) .string StringScripts.codec.asText (.normal x.subject,(original g).2.heap)
  flagsText : Strings.Coerced (ops (original g).2.scope).strings (original g).2.heap
    (text (flags g)) .string StringScripts.codec.asText
    (.normal (flags g),(original g).2.heap)
  matcher : Allocated (original g).2 g (x.id,x.realm)
  pattern : x.pattern = p
  separate : x.id ≠ (original g).1
  previous : Get (getter x.realm.scope) x.realm.heap (original g).1 (key "lastIndex")
    (.object (original g).1) 3 (.normal (.primitive (.number .posZero)),x.realm.heap)
  offset : ArraySearch.toLength (ArraySearch.truncate .posZero) = 0
  assigned : Objects.Set (getter x.realm.scope) x.realm.heap x.id (key "lastIndex")
    (.primitive (.number .posZero)) (.object x.id) 3 (.normal true,x.realm.heap)
  global : (flags g).contains 103 = x.global
  unicode : ((flags g).contains 117 || (flags g).contains 118) = x.unicode

theorem cloned (p : Pattern) (ok : Text.Representable s) (g : Bool) :
    Cloned p s g (clone p s g) := by
  have valid : Text.Representable (flags g) := Strings.allowed_iff.mp (by cases g <;> rfl)
  refine ⟨allocated _ _,selected g,Strings.coerce_iff.mp
    (Strings.Composition.as_text ok (ops (original g).2.scope).strings _),
    Strings.coerce_iff.mp (Strings.Composition.as_text valid (ops (original g).2.scope).strings _),
    allocated _ _,rfl,?_,?_,?_,?_,?_,?_⟩
  · exact (show 47 ≠ 46 by decide)
  · exact get_iff.mpr rfl
  · rw [ArraySearch.trunc_special.2.1];rfl
  · exact set_iff.mpr rfl
  · cases g <;> rfl
  · cases g <;> rfl

end JsProof.Test262.RegExpIterator
