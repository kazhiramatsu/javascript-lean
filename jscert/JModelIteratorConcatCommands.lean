import JModelIteratorConcatSession

/-!
The argument expression runs first. The returned helper and its heap are then bound in the caller. A checked throw also commits the callback heap before the next statement.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.ConcatClient
open Test262 Objects
open GeneratorMeta (V)
open IteratorPlan (Binding staticRead)
open IteratorTrace (Memory Response data root setLocal localValue helperProto reserve)
open IteratorBox.Driver (Actions core byRequest property)
open IteratorConcat (Session Query Command Destiny Target)
open Iteration.Helper (Request phase)
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch
  isolate isolate_eq update update_eq)

theorem private_store {W H A : Type} (h : H) (job : Code H A)
    (k : A × H → Code W Unit) (w : W) :
    store ((isolate h job).bind k) w = (effect job h >>= fun p => store (k p) w) := by
  rw [store_bind,isolate_eq]
  cases effect job h <;> rfl

def assign (b : Binding) (x : String) (v : V) : Code IteratorConcat.State Unit :=
  .read fun s => fetch (reserve s.heap b x) fun w =>
    .write {s with heap := setLocal s.heap x w v} (.done ())

theorem assign_eq (s : IteratorConcat.State) (b : Binding) (x : String) (v : V) :
    store (assign b x v) s = IteratorConcat.assignLocal s b x v := by
  rw [assign,store_read,store_fetch,IteratorConcat.assignLocal]
  rfl

def create (b : Binding) (x : String) (target : Target) : Code IteratorConcat.State Unit :=
  .read fun s => insist (IteratorConcat.installed s.heap) <|
    fetch (IteratorConcat.args s target) fun (vs,t) =>
      .write t <| (isolate t.heap (begin (IteratorConcat.actions t) vs)).bind fun (session,h) =>
        .write {t with heap := h,current := some session} <|
          assign b x (.object session.id)

theorem create_eq (s : IteratorConcat.State) (b : Binding) (x : String) (target : Target) :
    store (create b x target) s = IteratorConcat.create s b x target := by
  rw [create,store_read,store_test,IteratorConcat.create]
  apply continue_eq
  rintro ⟨⟩
  rw [store_fetch]
  apply continue_eq
  rintro ⟨vs,t⟩
  dsimp only
  rw [store_write,private_store,begin_eq]
  apply continue_eq
  rintro ⟨session,h⟩
  exact assign_eq _ _ _ _

def deliver (exit : Objects.Completion V) : Destiny → Code IteratorConcat.State Unit
  | none => .done ()
  | some (b,x) => match exit with
    | .normal v => assign b x v
    | _ => .blocked "cannot store an abrupt result"

theorem deliver_eq (s : IteratorConcat.State) (exit : Objects.Completion V) (dst : Destiny) :
    store (deliver exit dst) s = IteratorConcat.deliver s exit dst := by
  cases dst with
  | none => rfl
  | some d =>
    obtain ⟨b,x⟩ := d
    cases exit with
    | normal v => exact assign_eq s b x v
    | _ => rfl

def request (q : Query) (dst : Destiny) (err : Option String) : Code IteratorConcat.State Unit :=
  .read fun s => fetch (IteratorConcat.valid s q.owner) fun old =>
    (isolate s.heap (ask (IteratorConcat.actions s) old q.request)).bind fun ((fresh,exit),t) =>
      insist (IteratorTrace.found t err exit) <|
        .write {s with current := some fresh,heap := t} (deliver exit dst)

theorem request_eq (s : IteratorConcat.State) (q : Query) (dst : Destiny) (err : Option String) :
    store (request q dst err) s = IteratorConcat.request s q dst err := by
  rw [request,store_read,store_fetch,IteratorConcat.request]
  apply continue_eq
  intro old
  rw [private_store,ask_eq]
  cases IteratorConcat.ask (IteratorConcat.actions s) old s.heap q.request with
  | none => rfl
  | some p =>
    obtain ⟨fresh,exit,t⟩ := p
    dsimp only [Option.map,Option.bind_eq_bind,Option.bind,ConcatPlan.pack]
    rw [store_test,store_write,deliver_eq]
    rfl

end JsProof.JSCert.Registered.ConcatClient
