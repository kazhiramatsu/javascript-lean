import FlowClassGeneratorCheck

/-! First read the method from the Symbol.matchAll key of the literal,
    then coerce the subject. The constructor and species lookup come later. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpIterator.CloneFlow
open Objects
open Values (Text)
open Flow (Runs)
open Flow.Linear (machine expectTrue Confirms)
open RegExpContext.ContextFlow (Plan heapCell allocate allocate_effect)
open StringScripts (State World proto)
open StringScripts.StringFlow (V Code OutcomeCode)
open StringFlags (Realm Scope)
open StringMatchIterator (ctor species)
open StringFlags.FlagFlow (handler handles methods methods_models)
open RegExpCoercion.CoerceFlow (native native_iff)
open PrimitiveHome (key)
variable {r : Realm} {g : Bool} {i : ObjectId} {s : Text}

def method (i : ObjectId) : Plan Unit :=
  (property globalId (key "Symbol") (.object symbolId)).bind fun _ =>
  (property symbolId (key "matchAll") (.symbol Symbols.Constant.matchAll.id)).bind fun _ =>
    property i StringFlags.matchingKey (.object StringFlags.matchAll)

def select (i : ObjectId) : Plan Unit :=
  (property i (key "constructor") (.object ctor)).bind fun _ =>
    property ctor species (.object ctor)

theorem located (ok : Selected g i r) : Runs machine (method i) r () r :=
  .bind (fetched ok.globalKey) (.bind (fetched ok.keyValue) (fetched ok.method))

theorem selected (ok : Selected g i r) : Runs machine (select i) r () r :=
  .bind (fetched ok.constructor) (fetched ok.speciesRead)

def observedFlags (i : ObjectId) (g : Bool) : Plan Unit :=
  test (fun sc => StringFlags.FlagFlow.lookup sc i Strings.Protocol.flags)
    (.primitive (.text (flags g)))

theorem observed (ok : Selected g i r) : Runs machine (observedFlags i g) r () r :=
  accepted ((StringFlags.FlagFlow.lookup_iff ..).mpr
    (RegExpFlags.access_iff.mpr ok.flagsRead))

end JsProof.Test262.RegExpIterator.CloneFlow
