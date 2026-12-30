import ObjectIntlCanonicalDense

/-!
CanonicalizeLocaleList processes every item in order. An already
suitable first locale cannot hide a later malformed item. The suffix
beyond the error can contain arbitrary values.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.CaseList
open Values (Text)
open Canonical
open ArrayCallback.Dense (buffer data Suffix start)
open Locales (text present)
open ArraySearch (toLength truncate)

variable {S : Type} {h : Heap S} {i k a r : Nat} {xs : List Value} {bad : Text}
  {proto : Option ObjectId} {seen good result : Tags} {tail : List Value}

theorem renderBad (ops : Ops S) (yes : Locales.malformed bad = true) :
    render ops h (text bad) = some (.normal bad,h) :=
  Strings.coerce_iff.mpr (.value (Conversion.Exotic.run_iff.mp rfl)
    ((Locales.invalid yes).render ops.strings.codec))

theorem failedItem (call : Calls S) (strings : Strings.Ops S)
    (node : h.node i = some (buffer proto xs)) (small : xs.length ≤ Arrays.maxLength)
    (suff : Suffix xs k (good.map text ++ text bad :: tail))
    (ok : collect seen good = some result) (malformed : Locales.malformed bad = true) :
    Visited (plain call strings a r) i (good.map text ++ text bad :: tail).length k seen h
      (range (plain call strings a r) h) := by
  induction good generalizing k seen with
  | nil =>
    obtain ⟨below,pos,_⟩ := suff.next
    have read := present call node small below pos
    rw [List.map_nil,List.nil_append,List.length_cons,Visited]
    refine .thrown (.normal read.has ?_)
    change Gets (plain call strings a r) i k seen h (range (plain call strings a r) h)
    exact .normal read.get (.normal (renderBad _ malformed)
      (.invalid malformed (Locales.invalid malformed)))
  | cons x good ih =>
    rw [collect] at ok
    cases mapped : canonical x with
    | none => rw [mapped] at ok;cases ok
    | some y =>
      rw [mapped] at ok
      rw [List.map_cons,List.cons_append] at suff
      obtain ⟨below,pos,rest⟩ := suff.next
      have read := present call node small below pos
      rw [List.map_cons,List.cons_append,List.length_cons,Visited]
      refine .normal ?_ (ih (seen:=add seen y) rest ok)
      refine .normal read.has ?_
      change Gets (plain call strings a r) i k seen h (.normal (add seen y),h)
      exact .normal read.get (.normal (primitive _ mapped) (.addTag mapped (accepted mapped)))

def values (good : Tags) (bad : Text) (tail : List Value) := good.map text ++ text bad :: tail

theorem failed (call : Calls S) (strings : Strings.Ops S)
    (node : h.node i = some (buffer proto (values good bad tail)))
    (small : (values good bad tail).length ≤ Arrays.maxLength)
    (ok : collect [] good = some result) (malformed : Locales.malformed bad = true) :
    Traversed (plain call strings a r) i h (range (plain call strings a r) h) := by
  let n := (values good bad tail).length
  have len := (data call node (key:=Assign.lengthKey) (x:=ArrayCallback.indexValue n)
    (w:=true) (e:=false) (c:=false) rfl).2
  have finite : toLength (truncate (.ofNat n)) = n :=
    ArraySearch.length_nat (Nat.le_trans small (by decide))
  have num : Strings.Coerced strings h (ArrayCallback.indexValue n) .number
      strings.codec.asNumber (.normal (.ofNat n),h) := Strings.coerce_iff.mp rfl
  refine .normal len (.normal num ?_)
  rw [finite]
  exact failedItem call strings node small (start _) ok malformed

theorem early (call : Calls S) (strings : Strings.Ops S)
    (node : h.node i = some (buffer proto (values good bad tail)))
    (small : (values good bad tail).length ≤ Arrays.maxLength)
    (ok : collect [] good = some result) (malformed : Locales.malformed bad = true)
    (later : Tags → Heap S → Option (Outcome S Value)) :
    Outcome.after (collectInput (plain call strings a r) h (.object i)) later =
      some (.throwValue (.object h.nodes.length),(h.allocate {prototype:=some r}).2) := by
  have hit : collectInput (plain call strings a r) h (.object i) =
      some (range (plain call strings a r) h) :=
    scan_iff.mpr (failed call strings node small ok malformed)
  rw [hit];rfl

end JsProof.Objects.Intl.CaseList
