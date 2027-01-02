import FlowGlobalPrimitiveBinding

/-!
Look up the data descriptor before allocating its snapshot. Each
field query follows the variable binding back to the newly allocated
object. The address and the final heap are fixed by the initial store.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.GlobalPrimitiveComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Objects (Object Key ObjectId Calls)
open Values (Text)
open GlobalVisibility (Store ObjectAt varKey ascii)
open GlobalVisibilityComposition (define define_eq expect expected Hook)
open GlobalPrimitive (Variable Mode Field V Effect Fixed Assign Committed num kind
  root root_fixed declare declared_fixed setVar stored)
open FunctionNewComposition (read read_iff put put_iff)
variable {p : Script} {strict : Bool} {call : Hook} {h t u : Store} {x : Reserved}
  {i : ObjectId} {proto : Option ObjectId} {v : V} {m : Mode}

open GlobalPrimitive (packet shown)
open EvalBaseComposition (fresh fresh_eq)

def materialize (proto : Option ObjectId) (x : Reserved) : Code Store ObjectId :=
  .read fun h => fetch (h.node 0) fun o => fetch (o.own x.key) fun
  | .data value w e c => fresh (GlobalPrimitive.snapshot proto value w e c)
  | _ => .blocked "expected a data descriptor"

theorem materialized (fixed : Fixed x h 0) (proto) :
    effect (materialize proto x) h = some (h.allocate (packet proto x)) := by
  obtain ⟨o,node,own⟩ := fixed.slot
  rw [materialize,effect,node,fetch,own];rfl

def probe (call : Hook) (f : Field) : Code Store V :=
  (read call 0 Variable.desc.key 1).bind fun
    | .object j => read call j (varKey f.label) 1
    | _ => .blocked "descriptor reference lost"

theorem probe_eq (x : Reserved) (proto call f) :
    effect (probe call f) (shown proto x) = some
      (.primitive (.flag (Field.bit x.fixed f)),shown proto x) := by
  obtain ⟨_,_,saved,fields⟩ := GlobalPrimitive.descriptor x proto
  rw [probe,sequence,(committed saved call).2]
  exact trace_iff.mp (read_iff.mpr (fields call f))

def fields (call : Hook) (proto : Option ObjectId) (x : Reserved) (w e c : Bool) : Code Store Unit :=
  (create .desc).bind fun _ =>
    (materialize proto x).bind fun j =>
      (put call 0 Variable.desc.key (.object j) 1).bind fun _ =>
        (probe call .writable).bind fun a =>
          require (a = .primitive (.flag w)) <|
            (probe call .enumerable).bind fun b =>
              require (b = .primitive (.flag e)) <|
                (probe call .configurable).bind fun d =>
                  require (d = .primitive (.flag c)) (.done ())

theorem fields_iff {w e c} :
    Trace (fields call proto x w e c) (root x) () t ↔
      (GlobalPrimitive.Program.fields x w e c).Agrees ∧ t = shown proto x := by
  obtain ⟨fixed,_,saved,_⟩ := GlobalPrimitive.descriptor x proto
  have wrote := (committed saved call).1
  dsimp only [Objects.Heap.allocate] at wrote
  rw [Trace,store_trace,fields,store_prefix (created ..),store_continue (materialized fixed proto),
    store_prefix wrote,store_continue (probe_eq ..),guard_ok,
    store_continue (probe_eq ..),guard_ok,store_continue (probe_eq ..),finish_ok]
  simp only [Objects.Value.primitive.injEq,Values.Datum.flag.injEq,GlobalPrimitive.Program.Agrees,and_assoc]

end JsProof.Test262.GlobalPrimitiveComposition
