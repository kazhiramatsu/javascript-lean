import Test262IntlLocaleLengthAppend
import ObjectIntlRecordRead

/-!
DisplayNames on a bare symbol, not a symbol element of an array.
The first ToObject creates exactly one wrapper. Both accessor reads
use it. Resolution accepts the resulting locale list and language type.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLocaleLength
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
namespace Box
open SymbolPrototype (Slots protoId)
open Intl (instanceAt)
open Intl.Canonical (Tags Traversed collectInput scan_iff)
open Intl.Options.Record (Bag Initialized collect)
open GeneratorMeta (ascii)
open Assign (lengthKey indexKey)

def indexed : ArraySearch.Ops Slots where
  box := Assign.freshBox SymbolPrototype.realm.wrapperPrototype SymbolPrototype.remember
  get h i k := Objects.get getter h i k (.object i) 2
  has h i k := (search h i k 2).map (fun seen => (.normal seen.isSome,h))
  convert := fun _ _ => none

def conversion : Conversion.Operations Slots :=
  ⟨fun _ _ _ => none,fun _ _ => false,fun _ _ _ _ => none⟩
def strings : Strings.Ops Slots :=
  ⟨⟨fun _ => none,fun _ => none,fun _ => none⟩,conversion,Symbols.Constant.toPrimitive.id,fun _ _ => none⟩
def ops : Intl.Canonical.Ops Slots := ⟨indexed,strings,fun _ _ => none,33,3⟩
def en := ascii "en"
def language : Bag := [("type",str "language")]

def finish : Intl.Resolve.Continue Slots V := fun id tags options t => do
  guard (options = .object optionsId)
  let (.normal value,u) ← Objects.get reject t optionsId (key "type") options 1 | none
  let _ ← collect .display [("type",value)]
  guard (tags = [en])
  return (.normal (.object id),u)

structure Resolved : Prop where
  installed : Installed
  getters : CallsMade
  box : ArraySearch.toObject indexed service primitive = some (.normal boxedId,wrapper)
  list : Traversed ops boxedId wrapper (.normal [en],complete)
  whole : collectInput ops service primitive = some (.normal [en],complete)
  languageRead : Get reject complete optionsId (key "type") (.object optionsId) 1
    (.normal (str "language"),complete)
  order : ∃ results, Initialized .display language results
  created : Intl.Resolve.construct .display props fallback serviceCtor ops primitive (.object optionsId)
    ready finish = some (.normal (.object valueId),complete)
  missingControl : ∀ k : Intl.Resolve.Continue Slots V,
    Intl.Resolve.construct .display props fallback serviceCtor ops primitive .undef ready k =
      some (.typeError,complete)

theorem resolved : Resolved := by
  have collected : collectInput ops service primitive = some (.normal [en],complete) := by kernel_rfl
  refine ⟨installed,callsMade,?_,scan_iff.mp ?_,collected,get_iff.mpr ?_,
    Intl.Options.Record.accepted ?_,?_,Intl.Resolve.missing installed.constructed collected⟩
  · kernel_rfl
  · kernel_rfl
  · kernel_rfl
  · kernel_rfl
  · rw [Intl.Resolve.present installed.constructed collected];kernel_rfl

end Box
end JsProof.Test262.IntlLocaleLength
