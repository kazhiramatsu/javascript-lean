import Test262UriLiteral
import Test262StringUnitsTable

/-!
The projected literal array is dense and callback-free. Conversion of its numeric entries to one- and two-unit strings uses String.fromCharCode, preserving isolated UTF-16 units before the URI algorithm examines pairs.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UriSurrogates
open JsProof.Values JsProof.Objects
open UriCodec (Mode)
open UriReject (Ready Repeated)
open ErrorFamily (World)
open Arrays (maxLength slot)

/-- With valid uint16 arguments, ToUint16 contributes the same code unit
per argument in parameter-list order. -/
inductive Pieces : Text → Text → Prop where
  | done : Pieces [] []
  | next (unit : StringUnits.Invoke (.code u) [u]) (rest : Pieces xs ys) :
    Pieces (u::xs) (u::ys)

structure Make (s : Text) : Prop where
  method : StringUnits.Available
  converted : Pieces s s
  valid : Text.Representable s

theorem pieces (valid : Text.Valid s) : Pieces s s := by
  induction s with
  | nil => exact .done
  | cons _ _ ih =>
    have ok := UriEncode.cons_valid valid
    exact .next (NumericUnits.code ok.1) (ih ok.2)

theorem make (valid : Text.Representable s) : Make s :=
  ⟨StringUnits.available,pieces valid.1,valid⟩

theorem make_one (small : u < 65536) : Make [u] :=
  make ⟨Text.valid_singleton.mpr small,by simp only [List.length_cons,List.length_nil];decide⟩

theorem make_two (first : u < 65536) (last : v < 65536) : Make [u,v] :=
  make ⟨Text.valid_append.mpr ⟨Text.valid_singleton.mpr first,Text.valid_singleton.mpr last⟩,by simp only [List.length_cons,List.length_nil];decide⟩

def array (value : α → Objects.Value) (xs : List α) : Heap Unit :=
  ⟨[{}, ArrayCallback.Dense.buffer (some 0) (xs.map value)],()⟩

theorem entry {xs : List α} (value : α → Objects.Value) (index : i < xs.length) :
    slot ((xs.map value).map some) i = some (value xs[i]) := by
  induction xs generalizing i with
  | nil => cases index
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih (Nat.lt_of_succ_lt_succ index)

theorem indexed {xs : List α} (value : α → Objects.Value) (bound : xs.length ≤ maxLength)
    (index : i < xs.length) : StringUnits.DenseRead (array value xs) 1 i (value xs[i]) := by
  refine StringUnits.dense (xs := xs.map value) rfl ?_ ?_ (entry value index)
  · rw [List.length_map];exact bound
  · rw [List.length_map];exact index

def encoder : Mode → UriBinding.Native
  | .uri => .encode
  | .component => .encodePart

def decoder : Mode → UriBinding.Native
  | .uri => .decode
  | .component => .decodePart

theorem encoded (valid : Text.Representable s) (output : UriLiteral.Fits r)
    (ok : UriEncode.Encodes m s r) : UriLiteral.Call (encoder m) s r := by
  refine ⟨UriBinding.signature _,valid,UriReject.convert valid,?_,output⟩
  cases m <;> exact ok

theorem decoded (valid : Text.Representable s) (output : UriLiteral.Fits r)
    (ok : UriCodec.Decodes m s r) : UriLiteral.Call (decoder m) s r := by
  refine ⟨UriBinding.signature _,valid,UriReject.convert valid,?_,output⟩
  cases m <;> exact ok

end JsProof.Test262.UriSurrogates
