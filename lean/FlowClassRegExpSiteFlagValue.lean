import FlowClassRegExpFlagDefine

/-! A conversion object can hide a throwing method in the flags value.
    Allocate it between creation of the descriptor and definition of the
    property. Preserve all callbacks already installed on the receiver. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpMatch.SpeciesFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine expectTrue)
open Flow.Linear.Commands (receipt)
open RegExpContext.ContextFlow (Plan heapCell)
open RegExpCursor.CursorFlow (literalFields record_effect)
open PrimitiveHome (key)
open StringScripts (World proto)
open StringScripts.StringFlow (allocate)
open StringFlags (Realm)
open SpeciesConstructor (ctorKey)

def record (f : Fields) : Plan ObjectId := heapCell.embed (literalFields f)

theorem record_result (f r) :
    effect (record f) r = (fields r.heap f).map (fun v => (v.1,{r with heap := v.2})) := by
  rw [record,Flow.Linear.Cell.embedded,record_effect]
  rfl

def flagsDescriptor (f : Fields) : Plan ObjectId :=
  (heapCell.embed (allocate (proto 0))).bind fun i =>
  (record f).bind fun v => .read fun t =>
    .write {t with heap := t.heap.setNode i (proto 0 [(key "value",.fresh (.object v))])} (.done i)

theorem flags_effect (f r) :
    effect (flagsDescriptor f) r =
      (descriptor r.heap f).map (fun v => (v.1,{r with heap := v.2})) := by
  rw [flagsDescriptor,sequence,reserve,descriptor,Option.bind_eq_bind,Option.bind_some,
    sequence,record_result]
  rcases r.heap.allocate (proto 0) with ⟨_,t⟩
  dsimp only
  cases fields t f <;> rfl

def flags (f : Fields) : Plan Unit :=
  (flagsDescriptor f).bind (StringFlags.FlagFlow.modify literalId Strings.Protocol.flags)

theorem define_flags (f r) :
    effect (flags f) r = (defineFlags r f).map receipt := by
  rw [flags,sequence,flags_effect,defineFlags]
  cases descriptor r.heap f with
  | none => rfl
  | some pair =>
    obtain ⟨a,h⟩ := pair
    dsimp only [Option.bind_eq_bind,Option.bind_some,Option.map_some]
    rw [StringFlags.FlagFlow.modify_effect]
    generalize Objects.Properties.defineProperty _ _ _ _ _ _ _ = result
    rcases result with _ | ⟨(_|j|_)|_|_,t⟩ <;> try rfl
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    by_cases same : j = literalId
    · subst j; rfl
    rw [ite_eq_right same,ite_eq_right (Ne.symm same)]

def set (i : ObjectId) (k : Key) (v : Objects.Value) : Plan Unit :=
  heapCell.embed (AccessFlow.assign i k v)

theorem set_effect (i k v r) :
    effect (set i k v) r =
      (RegExpMatchReject.put r.heap i k v).map (fun h => ((),{r with heap := h})) := by
  rw [set,Flow.Linear.Cell.embedded,AccessFlow.assign_effect]
  change Option.map _ ((RegExpMatchReject.put r.heap i k v).map receipt) = _
  cases RegExpMatchReject.put r.heap i k v <;> rfl

end JsProof.Test262.RegExpMatch.SpeciesFlow
