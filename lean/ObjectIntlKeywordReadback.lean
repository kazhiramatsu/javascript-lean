import ObjectIntlKeywordOptions
import ObjectIntlConstruction
import ObjectIntlCanonicalResult

/-!
ECMA-402 §§15.3 and 15.5. The selected getter is inherited by an
ordinary branded object. A present slot, including the empty String,
returns a singleton before any implementation-defined data fallback.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Keyword
open Values (Text)
open Options (field)
open Locales (text)
open Canonical (Created)

def initialSlots : Intl.Slots := fun _ _ => false

def proto (k : Field) : Object :=
  ({prototype:=some 0} : Object).put (field k.name) (.accessor (some 2) none false true)
def heap (k : Field) : Heap Unit := ⟨[{},proto k,{}, {prototype:=some 1}, Arrays.build (some 0) 0 []],()⟩

def branded (i : Nat) := register initialSlots i .locale
def getter (e : Entry) : Calls Unit := fun _ self _ h =>
  if initialized (branded 3) Service.locale.name self then (.normal (text e.value),h)
  else (.typeError,h)

def label (k : Field) (e : Entry) :=
  enter (branded 3) Service.locale.name (.object 3) [] (heap k) fun _ _ h =>
    some (.normal (text (e.tag k)),h)

def lookup (slot : Option Text) (fallback : Unit → List Text) :=
  match slot with
  | some s => [s]
  | none => fallback ()

def query (k : Field) (e : Entry) (fallback : Unit → List Text) :=
  enter (branded 3) Service.locale.name (.object 3) [] (heap k) fun _ _ h =>
    Canonical.produce 4 (lookup (some e.value) fallback) h

structure Readable (k : Field) (e : Entry) : Prop where
  entry : initialized (branded 3) Service.locale.name (.object 3) = true
  get : Get (getter e) (heap k) 3 (field k.name) (.object 3) 2
      (.normal (text e.value),heap k)
  tostring : label k e = some (.normal (text (e.tag k)),heap k)
  preferred : ∀ fallback, query k e fallback = some (Canonical.normal 4 (heap k) [e.value])
  returned : Created 4 (heap k) [e.value]
  index : ∀ call,
    let t := (Canonical.normal 4 (heap k) [e.value]).2
    Get call t (heap k).nodes.length (Assign.indexKey 0) (.object (heap k).nodes.length)
      1 (.normal (text e.value),t)

theorem readable (k : Field) (e : Entry) : Readable k e := by
  have valid : initialized (branded 3) Service.locale.name (.object 3) = true :=
    initialized_here initialSlots 3 .locale
  have array := Canonical.created 4 (heap k) (tags:=[e.value]) (by change 1 ≤ Arrays.maxLength;decide)
  refine ⟨valid,?_,rfl,fun _ => array.returned,array,?_⟩
  · exact ⟨some ⟨1,.accessor (some 2) none false true⟩,
      .parent (o:={prototype:=some 1}) rfl rfl rfl
        (.own (o:=proto k) rfl (Object.own_put _ _ _)),.getter⟩
  · exact (array.indexed 0 (text e.value) (Nat.zero_lt_succ _) rfl).2

theorem explicitEmpty (fallback : Unit → List Text) :
    lookup (some []) fallback = [[]] ∧ lookup none fallback = fallback () := ⟨rfl,rfl⟩

end JsProof.Objects.Intl.Keyword
