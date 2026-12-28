import Test262RegExpResultCall
import ObjectStringEntries

/-! ToObject for named captures uses the same fresh wrapper and
UTF-16 indexed data properties as Object.assign. A syntactic guard
admits a named read only on a declared own field or on a materialized
wrapper property. A null, absent or throwing groups value can never
reach a named read. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpResult
open Objects
open StringScripts (World State wrapperPrototype)
open Values (Text)
open RegExpReplace (closing)

def box : RegExpReplace.Boxer State := fun h v => do
  let o ← Assign.wrapper wrapperPrototype v
  return h.allocate o

theorem boxed {h : World} (hit : box h v = some (i,t)) :
    ∃ o, Assign.wrapper wrapperPrototype v = some o ∧
      h.allocate o = (i,t) ∧ h.node i = none ∧ t.node i = some o ∧ h.extra = t.extra := by
  obtain ⟨o,wrapped,made⟩ := Assign.bind_some_iff.mp hit
  cases made
  exact ⟨o,wrapped,rfl,h.allocate_fresh o,h.node_allocate o,rfl⟩

theorem string_properties {h : World} (hit : box h (.primitive (.text s)) = some (i,t)) :
    ∃ o, t.node i = some o ∧ ∀ k, o.own k = StringIndex.own s (StringIndex.base (some 13) s) k := by
  obtain ⟨o,wrapped,_,_,node,_⟩ := boxed hit
  exact ⟨o,node,StringIndex.wrapper wrapped⟩

def available (fields : Fields) (name : Text) :=
  match fields.find? (fun p => decide (p.1 = RegExpUnit.groupsKey)) with
  | some (_, .named members) => members.any fun p => decide (p.1 = Key.string name)
  | some (_, .ordinary (.data (.datum d))) =>
    match d with
    | .undef | .null => true
    | _ => match Assign.wrapper wrapperPrototype (.primitive d) with
      | some o => (o.own (Key.string name)).isSome
      | none => false
  | none | some (_, .ordinary .poison) => true
  | _ => false

def accepts (fields : Fields) : Text → Bool
  | [] => true
  | c :: tail =>
    let good := if c = 36 then match tail with
      | 60 :: rest => match closing rest with
        | some (name,_) => available fields name
        | none => true
      | _ => true
    else true
    good && accepts fields tail

theorem guarded (ok : accepts fields (36 :: 60 :: raw) = true)
    (closed : closing raw = some (name,rest)) :
    available fields name = true := by
  rw [accepts,closed] at ok
  exact (Bool.and_eq_true_iff.mp ok).1

end JsProof.Test262.RegExpResult
