import ObjectIntlTagOrderAlias
import ObjectIntlCanonicalResult
import ObjectIntlLanguageEntry
import ObjectIntlSubclassSetup

/-!
A successful normalization has a full primary and suffix derivation.
A failed normalization alone never indicates RangeError. That path
requires an independently proven violation of the language grammar.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.TagOrder
open Values (Text)
open Options (ascii field)
open LanguageId (Entry)
open Locales (text)

def admitted (s : Text) :=
  let entry := (prepare s).1
  Strings.allowed s && !Language.rejected s && LocaleOptions.variants [] entry.tail &&
    stable (canonicalBase entry)

def canonical (rules : Rules) (s : Text) : Option Text := do
  guard (admitted s)
  let (raw,xs) := prepare s
  let tail ← extensions rules xs
  let root := canonicalBase raw
  return {root with tail:=sort id root.tail ++ tail}.render

structure Canonical (rules : Rules) (s answer : Text) : Prop where
  string : Strings.allowed s = true
  necessary : Language.Necessary s
  primary : (prepare s).1.language = (Language.parts s).1
  consumed : (prepare s).1.subtags ++ (prepare s).2 = (Language.parts s).2
  variants : LocaleOptions.Variants [] (prepare s).1.tail
  known : stable (canonicalBase (prepare s).1) = true
  result :
    let root := canonicalBase (prepare s).1
    ∃ tail, Extended rules (prepare s).2 tail ∧
      Normal id root.tail (sort id root.tail) ∧
      answer = {root with tail:=sort id root.tail ++ tail}.render

theorem concatenated (s : Text) :
    (prepare s).1.subtags ++ (prepare s).2 = (Language.parts s).2 := by
  have ext := (separated Language.variant (LanguageId.parse s).tail).join
  rw [← (LanguageId.parsed s).2]
  unfold prepare
  dsimp only [Entry.subtags]
  rw [List.append_assoc,ext]

theorem canonicalized {rules s answer} (ok : canonical rules s = some answer) :
    Canonical rules s answer := by
  obtain ⟨ready,rest⟩ := guarded ok
  obtain ⟨tail,accepted,eq⟩ := Assign.bind_some_iff.mp rest
  cases eq
  rw [admitted,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    Bool.not_eq_true',LocaleOptions.variants_iff] at ready
  exact ⟨ready.1.1.1,Canonical.envelope ready.1.1.2,rfl,concatenated s,
    ready.1.2,ready.2,tail,extended accepted,normal ..,rfl⟩

structure ListResult (answer : Text) : Prop where
  created : ∀ {S} (h : Heap S) p, Canonical.Created p h [answer]
  index : ∀ {S} (h : Heap S) p call,
    let t := (Canonical.normal p h [answer]).2
    Get call t h.nodes.length (Assign.indexKey 0) (.object h.nodes.length) 1
      (.normal (text answer),t)

theorem one (answer : Text) : ListResult answer := by
  have made : ∀ {S} (h : Heap S) p, Canonical.Created p h [answer] :=
    fun h p => Canonical.created p h (by change 1 ≤ Arrays.maxLength; decide)
  exact ⟨made,fun h p call => ((made h p).indexed 0 _ (Nat.zero_lt_succ _) rfl).2 call⟩

def base := (Subclass.basis "toString" false).heap
def instanceHeap := Subclass.created base 2
def brand := register (fun _ _ => false) 6 .locale

def say (value : Text) :=
  enter brand Service.locale.name (.object 6) [] instanceHeap fun _ _ h =>
    some (.normal (text value),h)

structure LocaleResult (s answer : Text) : Prop where
  allocate : Subclass.Uses .locale base 3 2 [text s]
  found : Get Temporal.Target.plain instanceHeap 6 (field "toString") (.object 6) 2
    (.normal (.object 4),instanceHeap)
  value : say answer = some (.normal (text answer),instanceHeap)

theorem label (s answer : Text) : LocaleResult s answer :=
  ⟨Subclass.uses _ _ ⟨_,.own (o:=Subclass.ctor) rfl (Object.own_put _ _ _),.data⟩,
    ⟨_,.parent (o:={prototype:=some 2}) rfl rfl rfl
      (.own (o:=Subclass.proto "toString" false) rfl (Object.own_put _ _ _)),.data⟩,rfl⟩

structure ResultOf (rules : Rules) (s answer : Text) : Prop where
  spelling : Canonical rules s answer
  canonicalLocales : ListResult answer
  construct : LocaleResult s answer

theorem result {rules s answer} (ok : canonical rules s = some answer) :
    ResultOf rules s answer := ⟨canonicalized ok,one _,label ..⟩

end JsProof.Objects.Intl.TagOrder
