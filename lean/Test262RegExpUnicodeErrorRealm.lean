import ObjectRegExpStrictGrammar
import ObjectRegExpSyntaxError
import Test262RegExpInvalidRealm

/-! Use one realm for a sequence of SyntaxError assertions. Each
call allocates a distinct uninitialized RegExp and SyntaxError. The
error constructor is read from the allocated object's prototype. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpUnicodeError
open Objects
open RegExpStrict (invalid Rejected rejected)
open RegExpInvalid (initial ops syntaxName regexpName syntaxPrototype syntaxCtor)
open RegExpIterator (globalId)
open RegExpMatch (Lookup)
open PrimitiveHome (key)
open BoxedBrand (link)
open RegExpFault (Input fault)
open StringScripts (World)

def Extends (h : World) := ∀ i o, initial.node i = some o → h.node i = some o
def prior (h : World) := (h.allocate (RegExpConstructor.raw ops.proto)).2
def next (h : World) := (prior h).allocate (fault syntaxPrototype)
def readBack (i : ObjectId) : Lookup := ⟨i,key "constructor",.object syntaxCtor⟩
def checkOne (x : Input) := (Strings.allowed x.pattern && Strings.allowed x.code) &&
  invalid x.pattern x.code

theorem start : Extends initial := fun _ _ eq => eq

theorem preserved (known : Extends h) : Extends (next h).2 :=
  fun i o old => Heap.allocate_preserves (Heap.allocate_preserves (known i o old) _) _

theorem names (known : Extends h) : syntaxName.Read h ∧ regexpName.Read h := by
  have root := known globalId ((initial.node globalId).getD {}) rfl
  exact ⟨⟨_,.own root (d := link syntaxCtor) rfl,.data⟩,
    ⟨_,.own root (d := link ops.ctor) rfl,.data⟩⟩

theorem proto (known : Extends h) :
    Get ops.getter h ops.ctor RegExpConstructor.protoKey (.object ops.ctor) ops.fuel
      (.normal (.object ops.proto),h) := by
  have root := known ops.ctor ((initial.node ops.ctor).getD {}) rfl
  exact ⟨_,.own (n := 2) root (d := .data (.object ops.proto) false false false) rfl,.data⟩

theorem thrown_name (known : Extends h) : (readBack (next h).1).Read (next h).2 := by
  have node := (prior h).node_allocate (fault syntaxPrototype)
  have inherited := preserved known syntaxPrototype ((initial.node syntaxPrototype).getD {}) rfl
  exact ⟨_,.parent node rfl rfl (.own inherited (d := link syntaxCtor) rfl),.data⟩

structure Step (h : World) (x : Input) : Prop where
  errorName : syntaxName.Read h
  constructorName : regexpName.Read h
  primitive : ops.strings.isRegExp h x.value = some (.normal false,h)
  prototype : Get ops.getter h ops.ctor RegExpConstructor.protoKey (.object ops.ctor) ops.fuel
    (.normal (.object ops.proto),h)
  bad : Rejected x.pattern x.code
  throws : RegExpSyntaxError.Raised ops invalid syntaxPrototype x h (next h).1 (next h).2
  expected : (readBack (next h).1).Read (next h).2

theorem step (known : Extends h) (ok : checkOne x = true) : Step h x := by
  obtain ⟨size,bad⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨(names known).1,(names known).2,rfl,proto known,rejected bad,
    RegExpSyntaxError.raised rfl (proto known) size bad syntaxPrototype,thrown_name known⟩

theorem Step.stops (ok : Step h x) (k : Objects.Value → World → Option (Outcome StringScripts.State A)) :
    Outcome.after (RegExpSyntaxError.run ops invalid syntaxPrototype x h) k =
      some (.throwValue (.object (next h).1),(next h).2) :=
  RegExpSyntaxError.interrupted ok.throws k

end JsProof.Test262.RegExpUnicodeError
