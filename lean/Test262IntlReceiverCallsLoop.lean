import Test262IntlReceiverCallsInvoke
import ObjectArrayDenseTrace
import Test262SymbolData
import Test262NumberText

/-!
Each callback first formats its diagnostic. Plain object and empty
array conversions use pristine inherited methods. Explicit String
on a symbol is different from implicit concatenation. No callback
throws past assert.throws and every index is visited once in order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlReceiverCalls
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ArrayCallback (Executes)
open ArrayCallback.Dense (buffer executes request events)
open GeneratorMeta (ascii)

def codec : Strings.Codec := ⟨NumberText.render,fun _ => none,fun _ => none⟩

def diagnostic (explicit : Bool) (v : V) : Option Text :=
  match v with
  | .object 12 => some (ascii "[object Object]")
  | .object 13 => some []
  | .symbol i =>
    if explicit ∧ i = Symbols.firstFree then some (SymbolPrototype.descriptive none)
    else none
  | _ => do
    let .normal text ← codec.asText v | none
    return text

theorem symbol_message :
    diagnostic true (.symbol Symbols.firstFree) = some (ascii "Symbol()") ∧
    diagnostic false (.symbol Symbols.firstFree) = none := ⟨rfl,rfl⟩

def callback (explicit : Bool) (f : API) (x : V) :=
  (diagnostic explicit x).isSome && rejects f x

def callbacks (explicit : Bool) (f : API) (xs : List V) :=
  captured f && decide (xs.length ≤ Arrays.maxLength) && xs.all (callback explicit f)

def Visits (xs : List V) (p : V → Bool) : Prop :=
  ∀ (call : Calls Unit) (h : Store) (i fn : ObjectId),
    h.node i = some (buffer (some 1) xs) →
    Executes (ArrayCallback.Dense.ops call fn p) h (request i fn)
      ⟨.normal .undef,h,events i fn 0 xs⟩ ∧ (events i fn 0 xs).length = xs.length

theorem visits {xs : List V} {p : V → Bool} (bounded : xs.length ≤ Arrays.maxLength)
    (ok : xs.all p = true) : Visits xs p :=
  fun call _ _ fn node => ⟨executes call fn node bounded ok,ArrayCallback.Dense.count ..⟩

structure Walk (explicit : Bool) (f : API) (xs : List V) : Prop where
  found : Captured f
  iterations : Visits xs (callback explicit f)
  success : ∀ x ∈ xs, (∃ msg, diagnostic explicit x = some msg) ∧ Denied f x

theorem walk {explicit : Bool} {f : API} {xs : List V} (ok : callbacks explicit f xs = true) :
    Walk explicit f xs := by
  rw [callbacks,Bool.and_eq_true,Bool.and_eq_true] at ok
  refine ⟨capture ok.1.1,visits (of_decide_eq_true ok.1.2) ok.2,?_⟩
  intro x member
  have next := (Values.checked_all _ _).mp ok.2 x member
  rw [callback,Bool.and_eq_true] at next
  refine ⟨?_,denied next.2⟩
  cases result : diagnostic explicit x with
  | none => rw [result] at next; cases next.1
  | some t => exact ⟨_,rfl⟩

end JsProof.Test262.IntlReceiverCalls
