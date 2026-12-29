import Test262ArrayViewConcatRead
import Test262ArrayViewConcatInputs

/-!
For every constructor in the parsed order, prove the loop, the two
construction paths and all five compareArray calls. Both outcomes of
the optional feature guard and both agent byte orders are covered.
The reference check protects against empty host assumptions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayViewConcat
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Fixed SetRead)
open Arrays (maxLength)
open CountedLoop (value Increment)
open DataViews (Bytes zeros)
open TypedArrayResize (format codec)
open ArrayConcat.Indexed (Input Expanded SameObjectTwice expanded paired)
open TypedArrays.Naturals (Exact)
set_option exponentiation.threshold 4096
open Objects.Compound.Power (Engine)
open TypedArrays.Naturals (Preserved unsigned_iff)
open Compound.ArithmeticNumber (remainder)

theorem supported {e : Element} {n : Nat} {m : Option Nat} (yes : baseline n e m = true) :
    Host (reference m) n e m := by
  cases m with
  | none => exact True.intro
  | some p =>
    rw [baseline] at yes
    obtain ⟨ok,ran⟩ := of_decide_eq_true yes
    exact ⟨_,ran,_,ok,rfl⟩

inductive Each (p : Program) (little : Bool) : List Element → List (Option Nat) → Prop where
  | done : Each p little [] []
  | more {e m es ms} : Host (reference m) p.number e m →
      (∀ impl, Host impl p.number e m →
        Scenario impl e p.number p.expected p.advertised little m) →
      Each p little es ms → Each p little (e::es) (m::ms)

theorem each {p : Program} {es : List Element} {ms : List (Option Nat)}
    (b : p.Bounds) (ok : runs p.number es ms = true) (little : Bool) : Each p little es ms := by
  induction es generalizing ms with
  | nil =>
    cases ms with
    | nil => exact .done
    | cons => cases ok
  | cons e es ih =>
    cases ms with
    | nil => cases ok
    | cons m ms =>
      rw [runs,Bool.and_eq_true,Bool.and_eq_true] at ok
      exact .more (supported ok.1.2)
        (fun _ host => scenario ok.1.1 host b.2.1 b.2.2.1 b.2.2.2 little)
        (ih ok.2)

def Passed (p : Program) :=
  p.Bounds ∧ ∀ enabled little, Each p little (p.roster enabled) (p.parameters enabled)

theorem sound {p : Program} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true] at ok
  have b := of_decide_eq_true ok.1.1
  refine ⟨b,fun enabled little => each b ?_ little⟩
  cases enabled
  · exact ok.1.2
  · exact ok.2

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,sound checked⟩

end JsProof.Test262.ArrayViewConcat
