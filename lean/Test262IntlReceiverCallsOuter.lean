import Test262IntlReceiverCallsLoop
import ObjectIntlResultTable

/-!
Object.getOwnPropertyNames over an ordinary two-property record,
then a second forEach for each distinct function. Local identity 9
in each member projection refers to a different captured function.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlReceiverCalls
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Intl.ResultTable (Payload Good result allowed admitted)
open GeneratorMeta (ascii)
def getterKey (a : API) := ascii (a.name ++ " getter")
def resultKey := ascii "resolvedOptions"
def keys (a : API) := [getterKey a,resultKey]
def functions (a : API) : Payload := fun k =>
  if k = getterKey a then .object 20 else .object 21

def select (a b : API) (name : V) : Option API :=
  if name = .primitive (.text (getterKey a)) then some a
  else if name = .primitive (.text resultKey) then some b
  else none

def outer (a b : API) (xs : List V) (name : V) : Bool :=
  match select a b name with
  | none => false
  | some api => callbacks false api xs

def nested (a b : API) (xs : List V) :=
  allowed (keys a) &&
  decide (select a b (.primitive (.text resultKey)) = some b) &&
  decide ((result (functions a) (keys a)).own (.string (getterKey a)) =
    some (.fresh (.object 20))) &&
  decide ((result (functions a) (keys a)).own (.string resultKey) =
    some (.fresh (.object 21))) &&
  (keys a).all (fun k => outer a b xs (.primitive (.text k)))

structure Twice (a b : API) (xs : List V) : Prop where
  names : ∀ (h : Store) (i : ObjectId) (factory : Arrays.Factory Unit)
    (call : Calls Unit) (box : Assign.Boxing Unit),
    h.node i = some (result (functions a) (keys a)) →
    ∃ out j, Enumerate.Enumerates (Enumerate.ordinary factory call box) h .names (.object i) out ∧
      out.result = .normal j ∧ Enumerate.Created factory h ((keys a).map Enumerate.spelling) j out.heap
  iterations : Visits ((keys a).map Enumerate.spelling) (outer a b xs)
  first : (result (functions a) (keys a)).own (.string (getterKey a)) = some (.fresh (.object 20))
  second : (result (functions a) (keys a)).own (.string resultKey) = some (.fresh (.object 21))
  firstCall : Walk false a xs
  secondCall : Walk false b xs

theorem twice {a b : API} {xs : List V} (ok : nested a b xs = true) :
    Twice a b xs := by
  rw [nested,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
  have good : Good (keys a) := admitted ok.1.1.1.1
  have one : select a b (.primitive (.text (getterKey a))) = some a := by
    rw [select,ite_eq_left rfl]
  have two := of_decide_eq_true ok.1.1.1.2
  refine ⟨fun _ _ factory call box node => good.names node factory call box,
    visits (by rw [List.length_map]; exact good.fits) ok.2,of_decide_eq_true ok.1.1.2,of_decide_eq_true ok.1.2,?_,?_⟩
  · have first : outer a b xs (.primitive (.text (getterKey a))) = true := (Bool.and_eq_true _ _).mp ok.2 |>.1
    rw [outer,one] at first; exact walk first
  · have last : outer a b xs (.primitive (.text resultKey)) && true = true :=
      (Bool.and_eq_true _ _).mp ok.2 |>.2
    rw [Bool.and_eq_true,outer,two] at last;exact walk last.1

end JsProof.Test262.IntlReceiverCalls
