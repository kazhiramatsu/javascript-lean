import ObjectStringNormalizeComposition
import ObjectStringNormalizationForm

/-! UAX #15 normalization of ECMAScript UTF-16 strings. The four
forms share the same canonical ordering. The two compatibility forms
also use the tagged mappings. The composed forms apply the same
canonical composition to the ordered, fully expanded code points. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Strings.Normalization
open Casing (Points Bounded Decoded)
open Entrance (Form)
open Values (Text)

def compatible : Form → Bool
  | .nfkc | .nfkd => true
  | _ => false

def composing : Form → Bool
  | .nfc | .nfkc => true
  | _ => false

def finish (composed : Bool) (xs : Points) := if composed then compose [] xs else xs

inductive Finished : Bool → Points → Points → Prop where
  | plain : Finished false xs xs
  | combined : Composed [] xs ys → Finished true xs ys

def Processed (f : Form) (xs ys : Points) : Prop :=
  ∃ expanded sorted, Expanded (compatible f) xs expanded ∧
    Reordered expanded sorted ∧ Finished (composing f) sorted ys

def Normalized (f : Form) (s w : Text) : Prop :=
  ∃ input out, Decoded s input ∧ Processed f input out ∧ w = Casing.units out

def process (fuel : Nat) (f : Form) (xs : Points) : Option Points := do
  let all ← expand (compatible f) fuel xs
  return finish (composing f) (order all)

def normalize (fuel : Nat) (f : Form) (s : Text) : Option Text := do
  let out ← process fuel f (Casing.decode s)
  return Casing.units out

variable {xs ys zs : Points} {s w t : Text} {f : Form} {b : Bool} {k : Nat}

theorem finish_iff : finish b xs = ys ↔ Finished b xs ys := by
  constructor
  · cases b with
    | false => intro ok;cases ok;exact .plain
    | true => intro ok;exact .combined (compose_iff.mp ok)
  · intro hit
    cases hit with
    | plain => rfl
    | combined done => exact done.exact

theorem processed (ok : process k f xs = some ys) : Processed f xs ys := by
  obtain ⟨all,step,endEq⟩ := Assign.bind_some_iff.mp ok
  cases endEq
  exact ⟨all,order all,expanded step,reordered all,finish_iff.mp rfl⟩

theorem Processed.eventually (ok : Processed f xs ys) :
    ∃ n, ∀ fuel ≥ n, process fuel f xs = some ys := by
  obtain ⟨all,sorted,first,sort,last⟩ := ok
  obtain ⟨n,h⟩ := first.eventually
  refine ⟨n,fun fuel big => ?_⟩
  rw [process,h fuel big]
  exact congrArg some ((congrArg (finish (composing f)) sort.exact).trans
    (finish_iff.mpr last))

theorem Processed.bounded (ok : Processed f xs ys) (valid : Bounded xs) : Bounded ys := by
  obtain ⟨all,sorted,first,sort,last⟩ := ok
  have small := sort.swaps.bounded (first.bounded valid)
  generalize composing f = b at last
  cases last with
  | plain => exact small
  | combined done => exact done.bounded (fun _ no => nomatch no) small

theorem Terminal.fixed (ok : Terminal b xs) : Expanded b xs xs := by
  induction ok with
  | nil => exact .nil
  | cons hit _ ih => exact .atom hit ih

theorem Processed.decomposed (ok : Processed f xs ys) (decomp : composing f = false) :
    Terminal (compatible f) ys ∧ Canonical ys ∧ Processed f ys ys := by
  obtain ⟨all,sorted,first,sort,last⟩ := ok
  rw [decomp] at last
  cases last
  have completed := sort.swaps.terminal first.terminal
  exact ⟨completed,sort.canonical,ys,ys,completed.fixed,order_iff.mp sort.canonical.fixed,
    by rw [decomp];exact .plain⟩

theorem normalized (hit : normalize k f s = some w) : Normalized f s w := by
  obtain ⟨out,step,done⟩ := Assign.bind_some_iff.mp hit
  cases done
  exact ⟨_,out,Casing.decoded s,processed step,rfl⟩

theorem Normalized.valid (ok : Normalized f s w) (valid : Text.Valid s) : Text.Valid w := by
  obtain ⟨_,_,decoded,done,rfl⟩ := ok
  exact Casing.units_valid (done.bounded (decoded.bounded valid))

theorem Normalized.eventually (ok : Normalized f s w) :
    ∃ n, ∀ fuel ≥ n, normalize fuel f s = some w := by
  obtain ⟨xs,ys,dec,done,rfl⟩ := ok
  obtain ⟨n,h⟩ := done.eventually
  refine ⟨n,fun fuel big => ?_⟩
  rw [normalize,dec.exact,h fuel big]
  rfl

theorem normalize_iff : (∃ k, normalize k f s = some w) ↔ Normalized f s w := by
  constructor
  · rintro ⟨_,hit⟩
    exact normalized hit
  · intro ok
    obtain ⟨n,all⟩ := ok.eventually
    exact ⟨n,all n (Nat.le_refl _)⟩

theorem Normalized.unique (one : Normalized f s w) (two : Normalized f s t) : w = t := by
  obtain ⟨a,left⟩ := one.eventually
  obtain ⟨b,right⟩ := two.eventually
  exact Option.some.inj ((left (a+b) (Nat.le_add_right _ _)).symm.trans
    (right (a+b) (Nat.le_add_left _ _)))

end JsProof.Objects.Strings.Normalization
