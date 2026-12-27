import Test262KeyedEffectsCoercion

/-!
Connect the receiver slot and GetSetRecord to all three actual reads.
The state at the start of the main loop includes every getter effect.
No observer or method is entered before this acquisition succeeds.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedEffects
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
variable {s : KeyedTable.State} {i : ObjectId} {xs : Keyed.Table}
  {r : Keyed.Record} {h t : World} {p : Layout} {reg : Keyed.Registered}
  {arg : Protocol}

theorem acquire_iff (own : s.table i = some ⟨.set,xs⟩) :
    acquire s arg i xs = some (r,h) ↔ Acquired s arg xs r h := by
  have slot : KeyedTable.slots s i = some .set := by
    unfold KeyedTable.slots;rw [own];rfl
  unfold acquire
  dsimp only
  rw [Keyed.receiver_ok slot]
  constructor
  · intro ok
    obtain ⟨⟨out,_⟩,record,ok⟩ := unpack ok
    cases out <;> try contradiction
    obtain ⟨_,eq,done⟩ := unpack ok
    cases done
    exact ⟨Keyed.record_iff.mp record,of_decide_eq_true (guarded eq)⟩
  · rintro ⟨record,eq⟩
    exact repack (Keyed.record_iff.mpr record)
      (repack (x := ()) (by rw [decide_eq_true eq];rfl) rfl)

theorem size_valid {m : Keyed.Size}
    (ok : Keyed.ReadSize (ops p arg) h i m t) (start : Sound reg h) : Sound reg t := by
  obtain ⟨raw,u,n,w,read,converted,computed⟩ := ok
  have first := get_valid (p := p) (arg := arg) read start
  have next := number_valid converted first
  rw [Keyed.sizeValue] at computed
  by_cases nan : n = .nan
  · rw [ite_eq_left nan] at computed;cases computed
  · rw [ite_eq_right nan] at computed
    cases kind : ArraySearch.truncate n <;> rw [kind] at computed <;> cases computed <;> exact next

theorem Acquired.valid (ok : Acquired s arg xs r h)
    (start : Keyed.Valid reg .set xs) : Keyed.Valid reg .set h.extra.live := by
  obtain ⟨⟨_,_,_,size,has,keys⟩,_,_⟩ := ok
  have phase := size_valid (reg := reg) size start
  have first := get_valid (p := layout s arg) (arg := arg) has.1 phase
  exact get_valid (p := layout s arg) (arg := arg) keys.1 first

theorem Acquired.read_order (ok : Acquired s arg xs r h) :
    let q := layout s arg
    let start := realm s arg xs
    ∃ raw t n u w y,
      Get (getter q arg) start q.self Keyed.sizeKey (.object q.self) start.nodes.length
        (.normal raw,t) ∧
      Strings.Coerced (numeric q arg) t raw .number (numeric q arg).codec.asNumber
        (.normal n,u) ∧ Keyed.sizeValue (ops q arg) u n = (.normal r.size,w) ∧
      Get (getter q arg) w q.self Keyed.hasKey (.object q.self) w.nodes.length
        (.normal (.object q.hasFn),y) ∧
      Get (getter q arg) y q.self Keyed.keysKey (.object q.self) y.nodes.length
        (.normal (.object q.keysFn),h) := by
  obtain ⟨⟨_,_,_,size,has,keys⟩,one,two⟩ := ok
  obtain ⟨_,_,_,_,read,converted,computed⟩ := size
  rw [one] at has
  rw [two] at keys
  exact ⟨_,_,_,_,_,_,get_iff.mpr read,Strings.coerce_iff.mp converted,computed,
    get_iff.mpr has.1,get_iff.mpr keys.1⟩
end JsProof.Test262.KeyedEffects
