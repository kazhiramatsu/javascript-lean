import Test262IntlCaseDottedMessage
import Test262IntlCaseDottedPoint
import ObjectIntlLocaleList
import ObjectArrayDenseTrace

/-!
Each iteration sees the same dense array cell on all three reads.
The condition is re-evaluated through the ordinary length slot and
the final index must equal the array length.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCaseDotted
open Values Objects


open Intl.Locales (text Present present)
open ArrayCallback.Dense (buffer data Suffix start)
open Strings.SpecialCase.Dot (Gap)

def acceptable (s : Text) := readUnits s && shape s && matchPoint s

structure Success (s : Text) (g : Gap) : Prop where
  read : ReadUnits s
  result : ∃ x diagnostic, Message s x diagnostic ∧ PointProof s x
  left : IntlCase.Answer (actual s g)
  right : IntlCase.Answer (base s)
  same : (actual s g).expected = (base s).expected ++ g.between

theorem success {s} (ok : acceptable s = true) (g : Gap) : Success s g := by
  rw [acceptable,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨x,msg,read,detail⟩ := describe ok.1.2
  have pair := pointProof read ok.2
  exact ⟨readUnits_sound ok.1.1,⟨x,msg,detail,pair⟩,pair.compare g,pair.rerun,rfl⟩

variable {S : Type} {call : Calls S} {h : Heap S} {i k n : Nat}
  {proto : Option ObjectId} {xs : List Objects.Value} {ss : List Text}

def Length (call : Calls S) (h : Heap S) (i n : Nat) :=
  (ArrayCallback.Dense.base call).get h i Assign.lengthKey =
    some (.normal (ArrayCallback.indexValue n),h)

inductive Loop (call : Calls S) (h : Heap S) (i n : Nat) (g : Gap) :
    Nat → List Text → Prop
  | stop : Length call h i n → Loop call h i n g n []
  | more {k : Nat} {s : Text} {ss : List Text} : Length call h i n → Present call h i k n (text s) → Success s g →
      Loop call h i n g (k+1) ss → Loop call h i n g k (s::ss)

theorem loop (node : h.node i = some (buffer proto xs))
    (small : xs.length ≤ Arrays.maxLength)
    (rest : Suffix xs k (ss.map text)) (ok : ss.all acceptable = true)
    (g : Gap) : Loop call h i xs.length g k ss := by
  have len : Length call h i xs.length :=
    (data call node (key:=Assign.lengthKey) (x:=ArrayCallback.indexValue xs.length)
      (w:=true) (e:=false) (c:=false) rfl).2
  induction ss generalizing k with
  | nil =>
    have eq : k = xs.length := rest.1
    rw [eq]
    exact .stop len
  | cons s ss ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    rw [List.map_cons] at rest
    obtain ⟨below,slot,next⟩ := rest.next
    exact .more len (present call node small below slot) (success ok.1 g) (ih next ok.2)

end JsProof.Test262.IntlCaseDotted
