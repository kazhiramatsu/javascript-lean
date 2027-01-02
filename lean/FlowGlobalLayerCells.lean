import FlowGlobalTopDelete
import Test262GlobalLayer

/-!
Lexical cells in a global environment have a pending phase.
The target need not be extensible. Rejection of an immutable write
is a delivered TypeError, distinct from a blocked operation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.GlobalLayerComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Objects (Object Key ObjectId Heap)
open Objects.TopLevel (Env find)
open Directive (key number)
open GlobalLayer (V Body room pending installed entry beforeA afterA beforeB afterB beforeC finish a b c)
abbrev Script := GlobalLayer.Program
abbrev Store := Heap Unit
variable {e t u : Env} {k : Key} {v : V} {w strict nested : Bool} {mode : Option Bool}
  {act : Body} {p : Script} {h g : Store}

def reserve (strict : Bool) (k : Key) (w : Bool) : Code Env Unit :=
  .read fun e => insist (room e k) <|
    fetch (e.declare (.script strict) k (if w then .mutable else .constant)) fun t =>
      .write t (.done ())

theorem reserve_eq (strict k w e) :
    store (reserve strict k w) e = GlobalLayer.reserve strict e k w := by
  rw [reserve,store_read,GlobalLayer.reserve]
  cases room e k with
  | false => rfl
  | true =>
    rw [insist,ite_eq_left rfl,ite_eq_left rfl,store_fetch]
    cases e.declare (.script strict) k (if w then .mutable else .constant) <;> rfl

theorem reserve_iff : Trace (reserve strict k w) e () t ↔
    find k e.locals = none ∧ (∀ d, e.target.own k = some d → d.configurable = true) ∧
      t = pending e k w := by
  rw [Trace,store_trace,reserve_eq,GlobalLayer.reserve_iff,GlobalLayer.ready,and_assoc]

def fill (k : Key) (v : V) : Code Env Unit := update fun e => e.initialize k v

theorem fill_eq (k v e) : store (fill k v) e = e.initialize k v := update_eq ..

def load (strict : Bool) (k : Key) : Code Env V :=
  .read fun e => fetch (e.read (.script strict) k) .done

theorem load_eq (found : e.read (.script strict) k = some v) :
    effect (load strict k) e = some (v,e) := by
  rw [load,effect,found];rfl

def write (strict : Bool) (k : Key) (v : V) : Code Env (Objects.Completion Unit) :=
  .read fun e => fetch (find k e.locals) fun
    | ⟨some _,true⟩ => fetch (e.assign (.script strict) k v) fun t => .write t (.done (.normal ()))
    | ⟨some _,false⟩ => .done .typeError
    | _ => .blocked "uninitialized binding"

theorem write_eq (strict k v e) : effect (write strict k v) e = GlobalLayer.write strict e k v := by
  rw [write,effect,GlobalLayer.write]
  rcases find k e.locals with _|⟨_|prior,w⟩
  · rfl
  · rfl
  cases w with
  | false => rfl
  | true => cases e.assign (.script strict) k v <;> rfl

def erase (strict : Bool) (k : Key) : Code Env Bool :=
  if strict then .blocked "strict unqualified delete"
  else .read fun e => fetch (find k e.locals) fun _ => .done false

theorem erase_eq (strict k e) : effect (erase strict k) e = GlobalLayer.erase strict e k := by
  cases strict with
  | true => rfl
  | false =>
    rw [erase,ite_eq_right (by decide),effect,GlobalLayer.erase]
    cases find k e.locals <;> rfl

end JsProof.Test262.GlobalLayerComposition
