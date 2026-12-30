import Test262StringIndexHooksResult

/-! Precedence and early termination are independent of the
expected answer. Log order is newest first. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace JsProof.Test262.StringIndexHooks
open Objects
open Values (Datum Text)
open PrimitiveHome (key)
open DataViewPrimitive (Log ResultHeap Reply Exception noGetter read record raise)

open Conversion (Hint)

def Converted (p : Hooks) (k : Hint) (out : Reply) :=
  Conversion.Exotic.Converts (ops p).conversion symbol (realm p) (some k) (.object 0) out

def requested (p : Hooks) := record (realm p) (.get (.symbol symbol))

def exoticCall (p : Hooks) (k : Hint) :=
  record (requested p) (.invoke 2 (.object 0) [Conversion.Exotic.argument (some k)])

theorem precedence (d : Datum) (k : Hint) (n s : Option Field) :
    let p : Hooks := ⟨some (.method (.give d)),n,s⟩
    Converted p k (.normal (.primitive d),exoticCall p k) := by
  apply Conversion.Exotic.run_iff.mp
  cases n <;> cases s <;> rfl

theorem no_fallback (k : Hint) (n s : Option Field) :
    let p : Hooks := ⟨some (.method .fresh),n,s⟩
    Converted p k (.typeError,((exoticCall p k).allocate plain).2) := by
  apply Conversion.Exotic.run_iff.mp
  cases n <;> cases s <;> rfl

theorem ordinary_number (d : Datum) (s : Option Field) :
    let p : Hooks := ⟨none,some (.method (.give d)),s⟩
    Converted p .number (.normal (.primitive d),
      record (record (requested p) (.get Conversion.valueOfKey)) (.invoke 3 (.object 0) [])) := by
  apply Conversion.Exotic.run_iff.mp
  cases s <;> rfl

theorem ordinary_string (d : Datum) (n : Option Field) :
    let p : Hooks := ⟨none,n,some (.method (.give d))⟩
    Converted p .string (.normal (.primitive d),
      record (record (requested p) (.get Conversion.toStringKey)) (.invoke 4 (.object 0) [])) := by
  apply Conversion.Exotic.run_iff.mp
  cases n <;> rfl

theorem noncallable (k : Hint) (n s : Option Field) :
    let p : Hooks := ⟨some .inert,n,s⟩
    Converted p k (.typeError,requested p) := by
  apply Conversion.Exotic.run_iff.mp
  cases n <;> cases s <;> rfl

theorem thrown (k : Hint) (n s : Option Field) :
    let p : Hooks := ⟨some (.method .custom),n,s⟩
    Converted p k (raise (exoticCall p k) .custom) := by
  apply Conversion.Exotic.run_iff.mp
  cases n <;> cases s <;> rfl

def attempt (p : ResultHeap) (k : Key) (i : ObjectId) :=
  record (record p (.get k)) (.invoke i (.object 0) [])

theorem retry_number (d : Datum) :
    let p : Hooks := ⟨none,some (.method .fresh),some (.method (.give d))⟩
    let h := (attempt (requested p) Conversion.valueOfKey 3).allocate plain
    Converted p .number (.normal (.primitive d),attempt h.2 Conversion.toStringKey 4) :=
  Conversion.Exotic.run_iff.mp rfl

theorem retry_string (d : Datum) :
    let p : Hooks := ⟨none,some (.method (.give d)),some (.method .fresh)⟩
    let h := (attempt (requested p) Conversion.toStringKey 4).allocate plain
    Converted p .string (.normal (.primitive d),attempt h.2 Conversion.valueOfKey 3) :=
  Conversion.Exotic.run_iff.mp rfl

end JsProof.Test262.StringIndexHooks
