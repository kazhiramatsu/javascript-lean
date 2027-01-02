import FlowClassRegExpSiteRaise

/-! Construct the borrowed receiver, including the inherited constructor
    and any own throwing match getter. Assignment of a number conversion
    object targets the existing lastIndex property. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpMatchError.ErrorFlow
open Objects
open Flow (Runs)
open Flow.Linear (sequence machine)
open RegExpContext.ContextFlow (Plan heapCell allocate allocate_effect)
open RegExpMatch (Site Pattern regular literalId initial literal borrowedBase)
open RegExpMatch.SpeciesFlow (badGetter raised record record_result set_effect register register_effect
  flags define_flags reserve snapshot execute_iff fails)
open RegExpMatchReject (put)
open SpeciesConstructor (ctorKey)
open StringFlags (Realm)
open StringFlags.FlagFlow (definePlan define_effect)
open StringScripts (World proto)
open StringScripts.StringFlow (Code V)

def inherit : Plan Unit :=
  (heapCell.embed (StringScripts.StringFlow.allocate (proto RegExpIterator.functionPrototype))).bind
    fun ctor => .read fun r =>
      let root : Object := {properties := [(Conversion.valueOfKey,BoxedBrand.link 2),
        (Conversion.toStringKey,BoxedBrand.link 3),(ctorKey,BoxedBrand.link ctor)]}
      .write {r with heap := r.heap.setNode 0 root} (.done ())

theorem inherited : Flow.Linear.effect inherit initial = some ((),borrowedBase) := rfl

def borrowed (yes : Bool) : Plan (Site Unit) :=
  inherit.bind fun _ =>
  (if yes then (heapCell.embed (RegExpMatch.AccessFlow.path
    (RegExpMatch.symbol "match" Symbols.Constant.matching.id))).bind fun _ =>
      badGetter StringScripts.matchKey
   else record [(Conversion.toStringKey,raise)]).bind fun i =>
  .read fun t => .done ⟨t,none,i,true,none⟩

theorem borrowed_effect (yes) :
    Flow.Linear.effect (borrowed yes) initial = (plain yes).map snapshot := by
  rw [borrowed,sequence,inherited,Option.bind_eq_bind,Option.bind_some,sequence,plain]
  cases yes with
  | false =>
    rw [ite_eq_right (by decide),record_result]
    dsimp only
    cases RegExpMatch.fields borrowedBase.heap [(Conversion.toStringKey,raise)] <;> rfl
  | true =>
    rw [ite_eq_left rfl,(RegExpMatch.SpeciesFlow.lookup ..).thenDo]
    dsimp only
    cases RegExpMatch.resolve borrowedBase.heap
      (RegExpMatch.symbol "match" Symbols.Constant.matching.id) <;> rfl

def finish (p : Pattern) : Plan (Site Unit) := .read fun r => .done (regular p r)

def customize (p : Pattern) : Change → Plan (Site Unit)
  | .getConstructor => (definePlan literalId ctorKey (.getter .error)).bind fun _ => finish p
  | .getFlags =>
    (definePlan literalId Strings.Protocol.flags (.getter .error)).bind fun _ => finish p
  | .getSpecies =>
    (heapCell.embed (RegExpMatch.AccessFlow.path RegExpMatchReject.speciesKey)).bind fun _ =>
    (badGetter StringMatchIterator.species).bind fun i =>
    (RegExpMatch.SpeciesFlow.set literalId ctorKey (.object i)).bind fun _ => finish p
  | .number =>
    (record [(Conversion.valueOfKey,raise)]).bind fun i =>
    (RegExpMatch.SpeciesFlow.set literalId RegExpExec.lastKey (.object i)).bind fun _ => finish p
  | .flags => (flags poison).bind fun _ => finish p
  | .callSpecies => register p ()

end JsProof.Test262.RegExpMatchError.ErrorFlow
