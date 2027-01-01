import JRestoreGuards

/-!
The port represents strings by lists of naturals. Shared.v:61–62 at
JSCert 891828c uses String.substring with TLC's abs on both arguments.
The pinned LibInt.v (1c072803) binds abs to Zabs_nat. We model those
equations on the 8-bit source alphabet and separately on UTF-16 units.
This proves agreement of these Lean functions in their stated domains.
It does not certify extraction or the parameters of JsNumber.v.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Restore
open Concrete Typed Erasure

/-- String.v, Coq V8.4pl6, lines 114–121. Make the alphabet explicit. -/
def sourceSlice {α : Type} (s : List α) (start count : Nat) : List α :=
  match s, start, count with
  | [], _, _ => []
  | _ :: _, 0, 0 => []
  | a :: tl, 0, n+1 => a :: sourceSlice tl 0 n
  | _ :: tl, i+1, n => sourceSlice tl i n

theorem sourceSlice_spec {α : Type} (s : List α) (i n : Nat) :
    sourceSlice s i n = (s.drop i).take n := by
  induction s generalizing i n with
  | nil => simp [sourceSlice]
  | cons x xs ih =>
    cases i with
    | zero => cases n <;> simp [sourceSlice,ih]
    | succ => simp [sourceSlice,ih]

def sourceSub {α : Type} (s : List α) (start count : Int) :=
  sourceSlice s start.natAbs count.natAbs

/-- The actual raw primitive in JNumbers discards negative signs by
clamping to zero. It does so before slicing. -/
theorem rawSubstring (cfg : Input) (s : List Nat) (i n : Int) :
    op cfg "string_sub" [units s,.z i,.z n] = units ((s.drop i.toNat).take n.toNat) := by
  rw [plain cfg _ (by decide)]
  simp only [op,units,T.ok,List.all_cons,List.all_nil]
  rfl

theorem sourceSubstring (cfg : Input) (s : List Nat) {i n : Int}
    (start : 0 ≤ i) (count : 0 ≤ n) :
    op cfg "string_sub" [units s,.z i,.z n] = units (sourceSub s i n) := by
  rw [rawSubstring,sourceSub,sourceSlice_spec,
      show i.natAbs = i.toNat by omega,show n.natAbs = n.toNat by omega]

/-- On source strings this result also commutes with widening each
byte. Widening is not UTF-8 decoding. -/
theorem sourceBytes (cfg : Input) (s : List (Fin 256)) {i n : Int}
    (start : 0 ≤ i) (count : 0 ≤ n) :
    op cfg "string_sub" [units (s.map Fin.val),.z i,.z n] =
      units ((sourceSub s i n).map Fin.val) := by
  rw [sourceSubstring cfg _ start count]
  simp only [sourceSub,sourceSlice_spec,List.map_drop,List.map_take]

theorem negativeStart (cfg : Input) :
    op cfg "string_sub" [units [97,98],.z (-1),.z 1] = units [97] ∧
    (sourceSub [97,98] (-1) 1 : List Nat) = [98] := by
  rw [rawSubstring]
  exact ⟨rfl,rfl⟩

theorem negativeCount (cfg : Input) :
    op cfg "string_sub" [units [97,98],.z 0,.z (-1)] = units [] ∧
    (sourceSub [97,98] 0 (-1) : List Nat) = [97] := by
  rw [rawSubstring]
  exact ⟨rfl,rfl⟩

end JsProof.JSCert.Restore

#print axioms JsProof.JSCert.Restore.sourceSlice_spec
#print axioms JsProof.JSCert.Restore.rawSubstring
#print axioms JsProof.JSCert.Restore.sourceSubstring
#print axioms JsProof.JSCert.Restore.sourceBytes
#print axioms JsProof.JSCert.Restore.negativeStart
#print axioms JsProof.JSCert.Restore.negativeCount
