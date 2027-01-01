import FlowKeyedSchedule
import Test262KeyedBrand

/-!
Canonical receivers are sufficient to decide the gate. Positive and
negative answers lift to arbitrary object identities, ambient heaps
and method bodies. Item arguments are evaluated before entering the
method. This profile observes only the receiver's own brand.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedBrandComposition
open Values Objects Flow.Linear KeyedBrand
open Keyed (Method Slots slot)
open GeneratorMeta (V num)
open KeyedGate (Trace invoke)
variable {s t : Env} {k : Brand} {item : Item} {c : Claim} {x : Command}
  {xs ys : List Command} {p : KeyedBrand.Program} {strict : Bool}


def receiver (i : ObjectId) : Item → V
  | .literal d => .primitive d
  | .symbol => .symbol i
  | _ => .object i

def slots (item : Item) (i : ObjectId) : Slots :=
  fun j => if j = i then item.brand else none

theorem realized (i : ObjectId) (item : Item) :
    Item.Realizes (slots item i) (receiver i item) item := by
  cases item with
  | literal => rfl
  | symbol => exact ⟨i,rfl⟩
  | _ => exact ⟨i,rfl,by rw [slots,ite_eq_left rfl];rfl⟩

def arguments {W : Type} : Nat → List Item → Code W (List V)
  | _,[] => .done []
  | i,y::ys => .read fun _ =>
    (arguments (i+1) ys).bind fun args => .done (receiver i y :: args)

def values : Nat → List Item → List V
  | _,[] => []
  | i,y::ys => receiver i y :: values (i+1) ys

theorem arguments_eq {W : Type} (i : Nat) (ys : List Item) (h : W) :
    effect (arguments i ys) h = some (values i ys,h) := by
  induction ys generalizing i with
  | nil => rfl
  | cons y ys ih => rw [arguments,effect,Flow.Linear.sequence,ih];rfl

theorem argument_count (i : Nat) (ys : List Item) : (values i ys).length = ys.length := by
  induction ys generalizing i with
  | nil => rfl
  | cons y ys ih => rw [values,List.length_cons,List.length_cons,ih]

def reject (k : Brand) (item : Item) : Code Env Unit :=
  (invoke (slots item 0) k (receiver 0 item) (fun _ => .done (.normal ()))).bind fun
    | .typeError => .done ()
    | _ => .blocked "method body reached"

theorem reject_eq (k : Brand) (item : Item) (s : Env) :
    store (reject k item) s =
      if item.brand = some k then none else some s := by
  rw [reject]
  by_cases eq : item.brand = some k
  · obtain ⟨i,recv,found⟩ := Keyed.has_slot_iff.mp
      ((Item.classified (realized 0 item)).trans eq)
    rw [ite_eq_left eq,recv,KeyedGate.accepted found]
    rfl
  · have no := fun yes => eq ((Item.classified (realized 0 item)).symm.trans yes)
    rw [ite_eq_right eq,KeyedGate.rejected no]
    rfl

theorem reject_iff : Trace (reject k item) s () t ↔ Blocks k item ∧ s = t := by
  rw [Trace,store_trace,reject_eq,blocks_iff]
  by_cases eq : item.brand = some k
  · rw [ite_eq_left eq]
    exact ⟨(fun bad => nomatch bad),fun bad => False.elim (bad.1 eq)⟩
  · rw [ite_eq_right eq]
    exact ⟨fun same => ⟨eq,Option.some.inj same⟩,fun ok => congrArg some ok.2⟩

theorem before_body {W A : Type} {actual : V} {table : Slots}
    (ok : Trace (reject k item) s () t) (matchesItem : Item.Realizes table actual item)
    (h : W) (kBody : ObjectId → Code W (Objects.Completion A)) :
    Trace (invoke table k actual kBody) h .typeError h :=
  KeyedGate.type_error (fun eq => blocks_iff.mp (reject_iff.mp ok).1
    ((Item.classified matchesItem).symm.trans eq))

def checkSize (k actual : Brand) : Code Env Unit :=
  (invoke (slots (.fresh actual) 0) k (receiver 0 (.fresh actual))
    (fun _ => .done (.normal (num 0)))).bind fun
    | .normal v => Flow.Linear.require (v = num 0) (.done ())
    | _ => .blocked "size getter rejected receiver"

theorem checkSize_eq (k actual : Brand) (s : Env) :
    store (checkSize k actual) s = if actual = k then some s else none := by
  have yes : slots (.fresh actual) 0 0 = some actual := rfl
  rw [checkSize,show receiver 0 (.fresh actual) = .object 0 from rfl,invoke,yes]
  by_cases eq : actual = k
  · rw [ite_eq_left (congrArg some eq),ite_eq_left eq];rfl
  · rw [ite_eq_right (fun same => eq (Option.some.inj same)),ite_eq_right eq];rfl

end JsProof.Test262.KeyedBrandComposition
