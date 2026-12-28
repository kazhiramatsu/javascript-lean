import Test262RegExpWordBinding

/-! Recheck species selection after exec replacement. Allocating the
original or clone never calls exec. The matcher keeps its internal
brand, so a non-callable property selects RegExpBuiltinExec. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.RegExpWord
open Objects
open Values (Text)
open Strings.Composition (text)
open StringScripts (World getter proto)
open RegExpIterator (flags Allocated Selected)
open PrimitiveHome (key)

def Binding.first (b : Binding) (g : Bool) := StringFlags.create b.realm (flags g)
def Binding.copy (b : Binding) (g : Bool) := StringFlags.create (b.first g).2 (flags g)
def Binding.start (b : Binding) (g : Bool) :=
  (b.copy g).2.heap.allocate (proto RegExpIterator.prototype)

structure Reloaded (b : Binding) (s : Text) (g : Bool) : Prop where
  original : Allocated b.realm g (b.first g)
  selection : Selected g (b.first g).1 (b.first g).2
  subject : Strings.Coerced StringCalls.ops (b.first g).2.heap (text s)
    .string StringScripts.codec.asText (.normal s,(b.first g).2.heap)
  flagsText : Strings.Coerced StringCalls.ops (b.first g).2.heap (text (flags g))
    .string StringScripts.codec.asText (.normal (flags g),(b.first g).2.heap)
  created : Allocated (b.first g).2 g (b.copy g)
  originalId : (b.first g).1 = 46
  originalPattern : RegExpIterator.Pattern.word.source = [92,119]
  cloneId : (b.copy g).1 = matcherId
  inputIndex : Get getter (b.copy g).2.heap (b.first g).1 last (.object (b.first g).1)
    1 (.normal (.primitive (.number .posZero)),(b.copy g).2.heap)
  toLength : ArraySearch.toLength (ArraySearch.truncate .posZero) = 0
  assigned : Objects.Set getter (b.copy g).2.heap matcherId last
    (.primitive (.number .posZero)) (.object matcherId) 1 (.normal true,(b.copy g).2.heap)
  global : (flags g).contains 103 = g
  unicode : ((flags g).contains 117 || (flags g).contains 118) = false
  id : (b.start g).1 = generatorId
  fresh : (b.copy g).2.heap.node generatorId = none
  ready : Live b.handler (.ready 0) (b.start g).2

theorem Binding.selected (b : Binding) (g : Bool) : Selected g (b.first g).1 (b.first g).2 := by
  cases g <;> exact ⟨get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl,
    get_iff.mpr rfl,RegExpFlags.access_iff.mp rfl,rfl,rfl,get_iff.mpr rfl⟩

theorem reloaded {b : Binding} (builtin : Builtin b.handler) (valid : Text.Representable s)
    (g : Bool) : Reloaded b s g := by
  have flagOk : Text.Representable (flags g) := Strings.allowed_iff.mp (by cases g <;> rfl)
  exact ⟨RegExpIterator.allocated _ _,b.selected g,
    Strings.coerce_iff.mp (Strings.Composition.as_text valid StringCalls.ops _),
    Strings.coerce_iff.mp (Strings.Composition.as_text flagOk StringCalls.ops _),
    RegExpIterator.allocated _ _,rfl,rfl,rfl,get_iff.mpr rfl,
    (by rw [ArraySearch.trunc_special.2.1];rfl),set_iff.mpr rfl,
    (by cases g <;> rfl),(by cases g <;> rfl),rfl,
    (b.copy g).2.heap.allocate_fresh (proto RegExpIterator.prototype),
    ⟨rfl,rfl,rfl,rfl,builtin⟩⟩

end JsProof.Test262.RegExpWord
