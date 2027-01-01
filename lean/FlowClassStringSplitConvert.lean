import FlowClassStringSplitGate
import FlowClassStringSplitSticky

/-! ToUint32(limit) precedes ToString(separator) on the fallback
    path. A zero limit does not bypass either primitive conversion. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringSplit.SplitFlow
open Objects
open Flow.Linear (effect sequence fetch insist machine emit expectTrue Confirms)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open Values (Text Datum Number)
open PrimitiveHome (key)
open StringScripts (World State getter)
open StringScripts.StringFlow (Code V OutcomeCode get get_effect fire fires allocate)
open Flow.Linear (effect_of_implements)
open StringCalls.ArgumentFlow (input input_effect asText asText_effect)
open Flow.StringProtocol (getV_iff)

def takeCount (d : Datum) : Code Nat :=
  if d = .undef then .done 4294967295
  else .read fun _ => fetch (StringScripts.codec.asNumber (.primitive d)) fun
    | .normal n => .done (modulo (ArraySearch.truncate n))
    | _ => .blocked "limit did not convert to a Number"

theorem count_effect (h d) : Reads h (takeCount d) (limit d) := by
  rw [Reads,takeCount,limit]
  by_cases isUndef : d = .undef
  · rw [ite_eq_left isUndef,ite_eq_left isUndef]
    rfl
  rw [ite_eq_right isUndef,ite_eq_right isUndef,effect]
  cases StringScripts.codec.asNumber (.primitive d) with
  | none => rfl
  | some c => cases c <;> rfl

theorem limit_iff {d n} : limit d = some n ↔ Limit d n := by
  refine ⟨limited,?_⟩
  intro proof
  cases proof with
  | default => rfl
  | given no converted => rw [limit,ite_eq_right no,converted];rfl

def collect (s : Text) (sep : Separator) (d : Datum) : Code (List Text) :=
  (takeCount d).bind fun n =>
    match sep with
    | .plain v => .read fun _ => fetch (StringReplace.convert v) fun q =>
      Flow.SplitFields.plain s (optional v q) n
    | .regexp p => Flow.SplitFields.sticky s p n

theorem collect_effect (s sep d h) :
    Reads h (collect s sep d) (fields s sep d) := by
  rw [collect,fields]
  apply Reads.bind (count_effect h d)
  intro n
  cases sep with
  | plain v =>
    rw [Reads,effect]
    dsimp only
    cases StringReplace.convert v with
    | none => rfl
    | some q =>
      exact Flow.SplitFields.plain_effect s (optional v q) n h
  | regexp p => exact Flow.SplitFields.sticky_effect s p n h

theorem fields_iff {s sep d xs} : fields s sep d = some xs ↔ Fields s sep d xs := by
  refine ⟨computed,?_⟩
  intro built
  cases built with
  | plain count codec _ result =>
    rw [fields,limit_iff.mpr count]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [StringReplace.convert,codec]
    exact congrArg some (Strings.Splitting.split_iff.mpr result)
  | regexp count result =>
    rw [fields,limit_iff.mpr count]
    exact congrArg some (Strings.Sticky.split_iff.mpr result)

end JsProof.Test262.StringSplit.SplitFlow
