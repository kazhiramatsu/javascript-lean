import Test262NumericRadixExact

/-!
Certificate checks avoid binary64 materialization in each iteration. The exactness and rounding lemmas restore the full operation and the rejection boundary.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumericRadix
open JsProof.Values JsProof.Values.Binary64
open NumericPrefix (Policy prescribed literal select digits Reads choose Call)
open NumericSpaces (checks Steps sequence entry)

namespace Event

def verified (r n : Nat) (src : Text) : Bool :=
  match choose (.ofNat r) src with
  | some (base,t) =>
      let d := digits base 0 0 t
      decide (base = r ∧ d.count ≠ 0 ∧ d.value = n)
  | none => false

theorem verified_iff {r n : Nat} : verified r n src = true ↔
    ∃ t d, choose (.ofNat r) src = some (r,t) ∧ Reads r 0 0 t d ∧ d.count ≠ 0 ∧ d.value = n := by
  rw [verified]
  constructor
  · intro ok
    split at ok
    next b t hit =>
      obtain ⟨eq,rest⟩ := of_decide_eq_true ok
      cases eq
      exact ⟨t,_,hit,NumericPrefix.reads_digits _ _ _ _,rest⟩
    next => cases ok
  · rintro ⟨t,d,hit,used,nz,eq⟩
    cases used.eq
    rw [hit]
    exact decide_eq_true ⟨rfl,nz,eq⟩

def check (e : Event) : Bool :=
  let a := NumericText.sign (e.s.dropWhile NumericText.space)
  decide (2 ≤ e.r ∧ e.r ≤ 36 ∧ e.n ≤ 2^53) &&
    Objects.Strings.allowed e.s &&
    decide (a.1 = e.neg ∧ a.2.length ≤ 1024) &&
    verified e.r e.n a.2

theorem checked : check e = true ↔ Good e := by
  rw [check,Good]
  dsimp only
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,
      verified_iff]
  constructor
  · rintro ⟨⟨⟨⟨lo,hi,sz⟩,vs⟩,sg,len⟩,d⟩
    exact ⟨lo,hi,sz,vs,sg,len,d⟩
  · rintro ⟨lo,hi,sz,vs,sg,len,d⟩
    exact ⟨⟨⟨⟨lo,hi,sz⟩,vs⟩,sg,len⟩,d⟩

theorem same (good : check e = true) (policy : Exact e p) :
    (NumericPrefix.Probe.mk e.call (.number (signed e.neg e.n))).check p = true :=
  NumericPrefix.Probe.checked.mpr ⟨_,invocation (checked.mp good) policy,rfl⟩

theorem unconditional (ok : Good e) (hard : prescribed e.r e.n) (p : Policy) :
    e.call.Effect p (signed e.neg e.n) :=
  invocation ok (fun no => False.elim (no hard))

theorem not_prescribed (ok : Good e) (soft : ¬prescribed e.r e.n) :
    e.call.eval NumericPrefix.reject = none := by
  obtain ⟨lo,hi,small,valid,neg,bound,t,d,ch,used,nz,n⟩ := ok
  have parse : NumericPrefix.parseInt NumericPrefix.reject e.s (.ofNat e.r) = none := by
    rw [NumericPrefix.parseInt]
    dsimp only
    rw [ite_eq_left bound,int32_exact lo hi,ch]
    change NumericPrefix.numeric _ _ _ _ = none
    rw [used.eq,NumericPrefix.numeric,ite_eq_right nz,n,NumericPrefix.select_option soft]
    rfl
  have render : NumericPrefix.flat.codec.asText (.primitive (.text e.s)) = some (.normal e.s) := by
    change (if Objects.Strings.allowed e.s then some (Objects.Completion.normal e.s) else none) = _
    exact ite_eq_left valid
  have str : Objects.Strings.toText NumericPrefix.flat NumericPrefix.empty (.primitive e.call.value) =
      some (.normal e.s,NumericPrefix.empty) :=
    Objects.Strings.coerce_iff.mpr
      (Objects.Strings.Coerced.value (Objects.Conversion.Exotic.run_iff.mp rfl) render)
  rw [Call.eval,NumericPrefix.run,str]
  change (match (NumericPrefix.parseInt NumericPrefix.reject e.s (.ofNat e.r)).map
      (fun x => (Objects.Completion.normal x, NumericPrefix.empty)) with
    | some (.normal n,_) => some n
    | _ => none) = none
  rw [parse]
  rfl

end Event

end JsProof.Test262.NumericRadix
