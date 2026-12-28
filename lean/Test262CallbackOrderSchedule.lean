import Test262CallbackOrderCompare

/-!
The unobservable comparison schedule is left arbitrary. For every finite sequence of pairs from the collected dense array the callback is total, has the required comparison signs and leaves the original heap unchanged. Stable ordering admits exactly one list of output values.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.CallbackOrder
open Objects
open GeneratorMeta (V num key fn ascii unpack repack)
open FunctionReturn (Frame enter)
open Values (Number Text)
open SortScripts (Realm State)
open Objects.ArraySort (Keyer SortKey le)

open Objects.ArraySort (Entry Ordered Stable decorate decorated sorted sorted_iff)

abbrev Schedule := List (Entry × Entry)

/-- Any pair may be compared repeatedly, with either argument order. -/
inductive Admitted (xs : List Entry) : Schedule → Prop
  | empty : Admitted xs []
  | more {a b tail} : a ∈ xs → b ∈ xs → Admitted xs tail → Admitted xs ((a,b)::tail)

def execute {S : Type} (strict : Bool) (state : S) :
    Schedule → Option (List Sign × S)
  | [] => some ([],state)
  | (a,b)::tail => do
    let r ← compare strict a.value b.value
    let (rs,t) ← execute strict state tail
    pure (r::rs,t)

inductive Correct : Schedule → List Sign → Prop
  | empty : Correct [] []
  | more {a b : Entry} {r rs tail} : Signs a.key b.key r →
      Correct tail rs → Correct ((a,b)::tail) (r::rs)

theorem consistent {S : Type} {items xs pairs}
    (keyed : decorate descending 0 items = some xs) (valid : Admitted xs pairs)
    (strict : Bool) (state : S) :
    ∃ rs, execute strict state pairs = some (rs,state) ∧
      Correct pairs rs ∧ rs.length = pairs.length := by
  induction valid with
  | empty => exact ⟨[],rfl,.empty,rfl⟩
  | @more a b tail left right _ ih =>
    have keys := (decorated keyed).2.2
    obtain ⟨r,h,ok⟩ := sign strict (keys a left).2 (keys b right).2
    obtain ⟨rs,t,equal,len⟩ := ih
    exact ⟨r::rs,repack h (repack t rfl),.more ok equal,congrArg Nat.succ len⟩

def Guaranteed (strict : Bool) (items result : List V) : Prop :=
  ∃ xs ys, decorate descending 0 items = some xs ∧ Stable xs ys ∧
    ys.map Entry.value = result ∧ result.Perm items ∧
    (∀ alt, Ordered descending items alt → result = alt) ∧
    ∀ pairs, Admitted xs pairs → ∀ state : Realm,
      ∃ rs, execute strict state pairs = some (rs,state) ∧
        Correct pairs rs ∧ rs.length = pairs.length

theorem guarantee_iff {items result} (strict : Bool) :
    sorted descending items = some result ↔ Guaranteed strict items result := by
  constructor
  · intro h
    have ordered := sorted_iff.mp h
    obtain ⟨xs,ys,keyed,stable,values⟩ := sorted_iff.mp h
    exact ⟨xs,ys,keyed,stable,values,ordered.perm,fun _ => ordered.unique,
      fun _ ok state => consistent keyed ok strict state⟩
  · rintro ⟨xs,ys,keyed,stable,values,_⟩
    exact sorted_iff.mpr ⟨xs,ys,keyed,stable,values⟩

end JsProof.Test262.CallbackOrder
