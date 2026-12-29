import Test262TypedImmutableDefineBag
import Test262CompoundNumbers
import Test262BigIntRadix

/-!
Restricted JSON.stringify with the actual diagnostic replacer. Its root
returns the newly created object unchanged. Every own property is an
enumerable data property with a simple ASCII key. No inherited toJSON
is installed. Accepted primitive outputs need no JSON string escapes.
The signed-zero check is the harness's strict zero and reciprocal test.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedImmutableDefine
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Immutable (Protection World)
open TypedArrayFamily (Family Features Visits)
open TypedArrayIndex (Snapshot Valid Classified)
open TypedArrayWrite (fromHeap fromView)
open ByteConversions (Column atIndex)
open ForOf.Resize (scalar)
open TypedImmutableGate (full Prepared Converted build prepare)
open Objects.Properties (Fields)
open Assign (indexKey)
open Assignments (ascii)
open TypedImmutableIndex (frozen)

open Objects.Properties (Field)
open Compound.ArithmeticNumber (run)
set_option exponentiation.threshold 4096

inductive Emitted : V → Text → Prop where
  | flag (b : Bool) : Emitted (flag b) (ascii (if b then "true" else "false"))
  | zero (zero : Number.posZero.strictEqual .posZero = true)
      (reciprocal : run (.ofNat 1) .posZero .div = some .posInfinity)
      (render : NumberText.render .posZero = some [48]) :
      Emitted (.primitive (.number .posZero)) [48]
  | negative (zero : Number.negZero.strictEqual .posZero = true)
      (reciprocal : run (.ofNat 1) .negZero .div = some .negInfinity) :
      Emitted (.primitive (.number .negZero)) [34,45,48,34]
  | big (print : BigIntRadix.Spells 10 z units) :
      Emitted (.primitive (.big z)) ([34] ++ units ++ [110,34])
  | digit (low : 48 ≤ u) (high : u ≤ 57) : Emitted (.primitive (.text [u])) [34,u,34]

def Allowed (x : V) := ∃ s, Emitted x s

def Safe (o : Object) :=
  o.Unique ∧ ∀ k desc, o.own k = some desc →
    ∃ (f : Field) (v : V), k = f.key ∧ desc = .fresh v ∧ Allowed v

theorem safe_empty : Safe {} :=
  ⟨.nil, fun _ _ h => by cases h⟩

theorem safe_write {o : Object} {x : V} (f : Field) (doPut : Bool)
    (ok : Safe o) (yes : Allowed x) : Safe (put o f doPut x) := by
  cases doPut
  · exact ok
  change Safe (o.put f.key (.fresh x))
  refine ⟨ok.1.put ..,fun k desc hit => ?_⟩
  by_cases same : k = f.key
  · subst k
    rw [Object.own_put] at hit
    exact ⟨f,x,rfl,(Option.some.inj hit).symm,yes⟩
  · rw [Object.own_put_other _ same] at hit
    exact ok.2 k desc hit

theorem safe_zero (b : Bool) : Allowed (zero b) := by
  cases b
  · exact ⟨_,.zero rfl rfl (by kernel_rfl)⟩
  · exact ⟨_,.big ((BigIntRadix.render_iff (r:=10) ⟨by decide,by decide⟩).mp rfl)⟩

theorem printable (m : Mask) (d : Change) (b : Bool) {s : Text}
    (alt : Allowed (.primitive (.text s))) : Safe (bag m d b s) := by
  have word (a : Bool) : Allowed (flag a) := ⟨_,.flag a⟩
  have ok : Allowed (d.value.pick (zero b) s) := by
    cases d.value
    · exact safe_zero b
    · exact alt
    · exact ⟨_,.negative rfl rfl⟩
  unfold bag copied
  exact safe_write _ _ (safe_write _ _ (safe_write _ _
    (safe_write _ _ (safe_write _ _ (safe_write _ _ (safe_write _ _
      (safe_write _ _ safe_empty (safe_zero _)) (word _)) (word _)) (word _))
    ok) (word _)) (word _)) (word _)

def join (first : Text) : Text → Text
  | [] => first
  | x::xs => first ++ 44::x::xs

inductive Members (o : Object) : List Key → Text → Prop where
  | nil : Members o [] []
  | cons (f : Field) (own : o.own f.key = some (.fresh v)) (value : Emitted v token)
      (rest : Members o ks tail) : Members o (f.key::ks)
        (join ([34] ++ ascii f.spelling ++ [34,58] ++ token) tail)

theorem listed {o : Object} (ok : Safe o) (keys : List Key)
    (inside : ∀ k ∈ keys, k ∈ o.creationOrder) : ∃ t, Members o keys t := by
  induction keys with
  | nil => exact ⟨[],.nil⟩
  | cons k ks ih =>
    obtain ⟨tail,rest⟩ := ih (fun j hit => inside _ (.tail _ hit))
    have seen := (o.mem_creationOrder k).mp (inside _ (.head _))
    cases own : o.own k with
    | none => rw [own] at seen;cases seen
    | some desc =>
      obtain ⟨f,v,rfl,rfl,token,ok⟩ := ok.2 k desc own
      exact ⟨_,.cons f own ok rest⟩
end JsProof.Test262.TypedImmutableDefine
