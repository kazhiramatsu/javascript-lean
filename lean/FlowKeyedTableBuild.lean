import FlowKeyedTableInput

/-!
After allocating the receiver, a dense iterable is consumed in a
local table. Only the finished table is published. Default derived
construction uses the original arguments and the child's NewTarget.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedTableComposition
open Values Objects Flow.Linear KeyedTable
open GeneratorMeta (V key flag num)
open Keyed (Method)
open KeyedGate (Trace)
variable {s t : KeyedTable.State} {i : ObjectId} {v : V} {out : Reply} {args : List V}
  {b : Brand} {target : Target} {m : Method} {c : Call} {e : KeyedTable.Expr}
  {xs ys : List Command} {p : KeyedTable.Program} {strict : Bool}


def populate (s : KeyedTable.State) (kind : Brand) (self : ObjectId) :
    Source → Query.Op Keyed.Table
  | .omit | .nullish _ => .done []
  | .iterable id n =>
    (expect s.heap self (key (adder kind).label) (.object (fn kind (adder kind)))).bind fun _ =>
    (expect s.heap id Assign.lengthKey (.primitive (.number (.ofNat n)))).bind fun _ =>
    (readAll s.heap id 0 n).bind fun vs =>
      (isolate [] (KeyedMethods.consume (ObjectBox.read s.heap) s.reg kind self vs)).bind fun table =>
        .done table.2

theorem populate_eq (s : KeyedTable.State) (kind : Brand) (self : ObjectId) (src : Source) :
    Query.eval (populate s kind self src) = fill s kind self src := by
  cases src with
  | iterable id n =>
    rw [populate,Query.bind,expect_eq,fill]
    apply continue_eq
    intro _
    rw [Query.bind,expect_eq]
    apply continue_eq
    intro _
    rw [Query.bind,readAll_eq]
    apply continue_eq
    intro vs
    rw [Query.bind,Query.run,store_effect,KeyedMethods.consume_eq]
    cases Keyed.consume (ObjectBox.read s.heap) s.reg kind self [] vs <;> rfl
  | _ => rfl

theorem populated {src : Source} {ys : Keyed.Table} :
    Trace (populate s b i src) () ys () ↔ Filled s b i ys src := by
  rw [Trace,Query.trace,populate_eq,fill_iff]

def create (r : Route) (src : Source) : Plan ObjectId :=
  .read fun s =>
    fetch (match r.child with
      | none => allocate s.heap src.args (ctor r.kind)
      | some child => ClassDefault.defaultBuild child (ctor r.kind) allocate s.heap src.args child)
      fun made => .write {s with heap := made.2} (.done made.1)

theorem create_eq (r : Route) (src : Source) (s : KeyedTable.State) :
    effect (create r src) s = (build r s src).map (fun made => (made.1,{s with heap := made.2})) := by
  change effect (fetch (build r s src) _) s = _
  rw [Flow.Linear.lookup]
  cases build r s src <;> rfl

theorem created {r : Route} {src : Source} :
    Trace (create r src) s i t ↔ ∃ h, Built r s src i h ∧ t = {s with heap := h} := by
  rw [Trace,trace_iff,create_eq]
  constructor
  · intro ok
    cases h : build r s src with
    | none => rw [h] at ok;cases ok
    | some pair =>
      obtain ⟨id,t⟩ := pair
      rw [h] at ok
      cases ok;exact ⟨_,build_iff.mp h,rfl⟩
  · rintro ⟨h,built,rfl⟩;rw [build_iff.mpr built];rfl

def constructPlan (c : Ctor) (items : Initial) : Plan V :=
  .read fun s =>
    fetch (resolve s c) fun r =>
    (source items).bind fun src =>
    (create r src).bind fun id => .read fun t =>
    (isolate () (populate t r.kind id src)).bind fun filled =>
      .write (t.save id r.kind filled.1) (.done (.object id))

theorem construct_eq (s : KeyedTable.State) (c : Ctor) (items : Initial) :
    effect (constructPlan c items) s = construct s c items := by
  rw [constructPlan,effect,Flow.Linear.lookup,construct]
  apply continue_eq
  intro r
  rw [Flow.Linear.sequence,source_eq]
  apply continue_eq
  rintro ⟨src,t⟩
  dsimp only
  rw [Flow.Linear.sequence,create_eq]
  cases build r t src with
  | none => rfl
  | some pair =>
    obtain ⟨id,h⟩ := pair
    dsimp only [Bind.bind,Option.bind,Option.map]
    rw [effect,Flow.Linear.sequence,isolate_eq,Query.result,populate_eq]
    cases fill {t with heap := h} r.kind id src <;> rfl

theorem constructed {c : Ctor} {items : Initial} :
    Trace (constructPlan c items) s v t ↔ Constructed s c items v t := by
  rw [Trace,trace_iff,construct_eq,construct_iff]

theorem initial_valid {c : Ctor} {items : Initial}
    (made : Trace (constructPlan c items) s v t) :
    ∃ i b xs, v = .object i ∧ t.table i = some ⟨b,xs⟩ ∧ Keyed.Valid t.reg b xs :=
  (constructed.mp made).valid

end JsProof.Test262.KeyedTableComposition
