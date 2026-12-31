import Test262SmTypedFixedCore

/-!
For an arbitrary nonempty fixed view with arbitrary ordinary properties, the first index blocks sealing and freezing. The TypeError retains the successful prevention step. All ordinary descriptors survive untouched, and both integrity tests report false.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedFixed
open Objects
open Objects.Integrity (Ops Level Mutation Task close ordinary)
open Objects.Properties (Fields)
open TypedArrays (Witness Capacity)
open TypedArrays.Extensibility (Backing)
open TypedArrayIndex (Snapshot Valid Classified)
open TypedArrayWrite (fromHeap fromView defineIndexed)
open Assign (indexKey)
open Values (Number Text)



variable {S : Type}
variable {a : Snapshot} {b : Backing} {o : Objects.Object} {h t : Heap S}

theorem head_refused (valid : Valid a.record .posZero 0)
    (h : Heap S) (b : Backing) (level : Level) :
    Integrity.visit (ops a b) h a.record.id (indexKey 0) (.set level) =
      some (.typeError,h) := by
  cases level with
  | sealed =>
    exact Integrity.reject_change (refused (d:=Integrity.fixed) valid h b rfl rfl)
  | frozen =>
    have visit := Integrity.reject_change (refused
      (d:=Integrity.patch .frozen (.fresh (a.value 0))) valid h b rfl rfl)
    rw [Integrity.visit,descriptor valid h b]
    exact visit

theorem trailing {n} (size : a.record.length = some (n+1))
    (node : h.node a.record.id = some o) (b : Backing) :
    (ops a b).keys h a.record.id =
      some (.normal (indexKey 0 :: TypedArrays.Keys.emit 1 n o.ownKeys),h) := by
  rw [enumerated node b,TypedArrays.Keys.active size]
  rfl

theorem check_after {ks} (off : (ops a b).extensible h a.record.id =
    some (.normal false,h))
    (order : (ops a b).keys h a.record.id = some (.normal ks,h)) (level : Level) :
    Integrity.run (ops a b) h a.record.id (.check level) =
      Integrity.walk (ops a b) a.record.id (.check level) h ks := by
  rw [Integrity.run,Integrity.beginTask,off]
  change Integrity.after ((ops a b).keys h a.record.id) _ = _
  rw [order]
  rfl

theorem nonempty {n} (size : a.record.length = some (n+1))
    (node : h.node a.record.id = some o) (b : Backing)
    (level : Level) :
    Integrity.run (ops a b) h a.record.id (.check level) = some (.normal false,h) := by
  have ext : (ops a b).extensible h a.record.id = some (.normal o.extensible,h) := by
    dsimp only [ops,ordinary]
    rw [node]; rfl
  cases value : o.extensible with
  | true =>
    rw [value] at ext
    exact Integrity.extensible_stops ext level
  | false =>
    rw [value] at ext
    rw [check_after ext (trailing size node b) level]
    exact Integrity.stopped (descriptor (first size) h b) (by cases level <;> rfl) _

theorem attempted {n} (size : a.record.length = some (n+1))
    (node : h.node a.record.id = some o) (fixed : Fixed a b) (level : Level) :
    Integrity.run (ops a b) h a.record.id (.set level) =
      some (.typeError,h.setNode a.record.id (close o)) := by
  have ordered := trailing size (Heap.node_setNode node (close o)) b
  rw [Integrity.closed_first (closed node fixed).1 ordered,Integrity.walk,head_refused (first size)]
  rfl

theorem refused_with_state {n} (size : a.record.length = some (n+1))
    (node : h.node a.record.id = some o) (fixed : Fixed a b) (level : Level) :
    let post := h.setNode a.record.id (close o)
    Mutation.run (ops a b) h a.record.id (.set level) = some (.typeError,post) ∧
    (ops a b).extensible post a.record.id = some (.normal false,post) ∧
    post.node a.record.id = some (close o) ∧
    (∀ k, (close o).own k = o.own k) ∧
    ∀ after, Integrity.run (ops a b) post a.record.id (.check after) =
      some (.normal false,post) := by
  have base := Heap.node_setNode node (close o)
  refine ⟨?_,(closed node fixed).2,base,fun _ => rfl,nonempty size base b⟩
  rw [Mutation.run,Integrity.apply,attempted size node fixed]
  rfl

end JsProof.Test262.SmTypedFixed
