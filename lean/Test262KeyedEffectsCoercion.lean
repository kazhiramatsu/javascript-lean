import Test262KeyedEffectsRealm

/-!
Frame conditions through data access, getters, exotic lookup, both
ordinary conversion attempts and ToNumber. Even a getter with a side
effect must preserve the receiver's valid keyed data.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedEffects
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def Sound (reg : Keyed.Registered) (h : World) := Keyed.Valid reg .set h.extra.live

variable {reg : Keyed.Registered} {p : Layout} {arg : Protocol} {h t : World}
  {i : ObjectId} {k : Key} {v : V} {args : List V} {out : Outcome Effects V}

theorem getter_valid (p : Layout) (arg : Protocol) (id : ObjectId) (self : V)
    (start : Sound reg h) : Sound reg (getter p arg id self [] h).2 := by
  unfold getter
  split
  · split
    · cases arg.coerced with
      | none => exact start
      | some pair => cases pair;exact start
    · split
      · cases arg.getHas with
        | none => exact start
        | some es => exact (edits_iff.mp (rfl : applyAll h.extra es = _)).valid start
      · split
        · cases arg.getKeys with
          | none => exact start
          | some es => exact (edits_iff.mp (rfl : applyAll h.extra es = _)).valid start
        · exact start
  · exact start

theorem get_valid (read : get p arg h i k = some out) (start : Sound reg h) : Sound reg out.2 := by
  obtain ⟨hit,_,observed⟩ := get_iff.mpr read
  generalize hit.map Found.descriptor = desc at observed
  cases observed with
  | getter => exact getter_valid _ _ _ _ start
  | _ => exact start

theorem conversion_frame {fn : V} (ok : convertCall p arg h fn v args = some out) :
    ∃ x y, arg.coerced = some (x,y) ∧ args = [] ∧ fn = .object p.convertFn ∧
      out = (.normal (.primitive (.number arg.count)),event h y) := by
  unfold convertCall at ok
  cases c : arg.coerced with
  | none => rw [c] at ok;cases ok
  | some pair =>
    cases pair
    rw [c] at ok
    cases v <;> try contradiction
    obtain ⟨_,valid,ok⟩ := unpack ok
    obtain ⟨found,_,ok⟩ := unpack ok
    cases found with
    | none => cases ok
    | some f =>
      obtain ⟨_,desc⟩ := f
      cases desc <;> try contradiction
      obtain ⟨_,_,done⟩ := unpack ok
      cases done
      obtain ⟨fn,empty⟩ := of_decide_eq_true (guarded valid)
      exact ⟨_,_,rfl,empty,fn,rfl⟩

theorem call_valid {fn : V} (ok : convertCall p arg h fn v args = some out)
    (start : Sound reg h) : Sound reg out.2 := by
  obtain ⟨_,_,_,_,_,rfl⟩ := conversion_frame ok
  exact start

theorem attempt_valid {x : Outcome Effects (Option V)}
    (ok : Conversion.Attempts (conversion p arg) h i k x)
    (start : Sound reg h) : Sound reg x.2 := by
  cases ok with
  | typeError read | thrown read | skipped read _ => exact get_valid read start
  | called read _ call =>
    dsimp only [conversion] at call read
    have done := call_valid call (get_valid read start)
    exact done

theorem finish_frame (x : Outcome Effects (Option V)) : (Conversion.finish x).2 = x.2 := by
  unfold Conversion.finish
  split <;> rfl

theorem ordinary_valid {hint : Conversion.Hint}
    (ok : Conversion.Ordinary (conversion p arg) h i hint out)
    (start : Sound reg h) : Sound reg out.2 := by
  cases ok with
  | typeError read | thrown read | immediate read => exact attempt_valid read start
  | fallback first second =>
    rw [finish_frame]
    exact attempt_valid second (attempt_valid first start)

theorem exotic_valid {hint : Option Conversion.Hint} {sym : SymbolId}
    (ok : Conversion.Exotic.Converts (conversion p arg) sym h hint v out)
    (start : Sound reg h) : Sound reg out.2 := by
  cases v with
  | object _ =>
    cases ok with
    | typeError read | thrown read => exact get_valid read start
    | invalid read _ _ =>
      have done := get_valid read start
      exact done
    | fallback read _ converted => exact ordinary_valid converted (get_valid read start)
    | called read _ _ call =>
      rw [Conversion.Exotic.conclude,finish_frame]
      dsimp only [conversion] at call read
      have done := call_valid call (get_valid read start)
      exact done
  | _ => cases ok;exact start

theorem number_valid {n : Number}
    (ok : (ops p arg).number h v = some (.normal n,t)) (start : Sound reg h) : Sound reg t := by
  have done : Strings.Coerced (numeric p arg) h v .number (numeric p arg).codec.asNumber
      (.normal n,t) := Strings.coerce_iff.mp ok
  cases done with
  | value converted _ => exact exotic_valid converted start
end JsProof.Test262.KeyedEffects
