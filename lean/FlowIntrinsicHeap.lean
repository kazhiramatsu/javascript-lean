import FlowSeries
import Test262IntrinsicOwnPublish

/-!
Shared operations on ordinary heaps. Descriptor metadata is read without
invoking a getter. A separate value read requires the same normal result
under every callback. This permits getters on a descriptor's subject
without assuming that they have been called.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntrinsicPlans
open Objects IntrinsicOwn
open GeneratorMeta (V key flag ascii)
open Flow (Runs)
variable {S A B : Type} {h t u : Heap S} {i j gl proto : ObjectId}
  {k : Key} {v x : V} {o : Object} {d : Descriptor} {b : Bool}
  {p : IntrinsicOwn.Program} {site : Address} {a : Assertion}
  {callable : ObjectId → Prop} {xs ys : List Assertion}

abbrev Code (S A : Type) := Flow.Plan (Heap S) Empty Unit A
abbrev Machine (S : Type) := Flow.System (Heap S) Empty Unit
abbrev expansion {S : Type} : Flow.Expansion (Heap S) Empty Unit := Empty.elim
abbrev system {S : Type} : Machine S := Flow.plain expansion

def Trace (op : Code S A) (h : Heap S) (a : A) (t : Heap S) :=
  Flow.VM.Trace expansion (Flow.VM.start op h) (Flow.VM.start (.done a) t)

variable {sys : Machine S} {op : Code S A} {first : Code S Unit} {f : A → Code S B}
  {arg : A} {out : B}

theorem trace_iff : Trace op h arg t ↔ Runs system op h arg t := Flow.VM.execution_iff

theorem deterministic {other : A} (left : Runs sys op h arg t) (right : Runs sys op h other u) :
    arg = other ∧ t = u := by
  induction left generalizing u with
  | done => cases right; exact ⟨rfl,rfl⟩
  | read _ ih => cases right with | read tail => exact ih tail
  | write _ ih => cases right with | write tail => exact ih tail
  | request => contradiction

theorem unique {other : A} (left : Trace op h arg t) (right : Trace op h other u) :
    arg = other ∧ t = u := deterministic (trace_iff.mp left) (trace_iff.mp right)

theorem bind_iff : Trace (op.bind f) h out t ↔
    ∃ arg u, Trace op h arg u ∧ Trace (f arg) u out t := by
  rw [trace_iff,Runs.bind_iff]
  exact exists_congr fun _ => exists_congr fun _ => and_congr trace_iff.symm trace_iff.symm

def seq (first : Code S Unit) (op : Code S A) : Code S A :=
  first.bind fun _ => op

theorem seq_iff : Runs sys (seq first op) h arg t ↔
    ∃ u, Runs sys first h () u ∧ Runs sys op u arg t := by
  rw [seq,Runs.bind_iff]
  exact ⟨fun ⟨⟨⟩,_,x,y⟩ => ⟨_,x,y⟩,fun ⟨_,x,y⟩ => ⟨(),_,x,y⟩⟩

theorem trace_seq : Trace (seq first op) h arg t ↔
    ∃ u, Trace first h () u ∧ Trace op u arg t := by
  rw [trace_iff,seq_iff]
  exact exists_congr fun _ => and_congr trace_iff.symm trace_iff.symm

def ensure (test : Bool) : Code S Unit :=
  if test then .done () else .blocked "unexpected intrinsic observation"

theorem ensure_iff : Runs sys (ensure b) h () t ↔ b = true ∧ h = t := by
  cases b with
  | true => exact ⟨fun ok => by cases ok; exact ⟨rfl,rfl⟩,fun ⟨_,eq⟩ => by cases eq; exact .done⟩
  | false => exact ⟨fun bad => (by cases bad),fun bad => by cases bad.1⟩

def node (i : ObjectId) : Code S Object :=
  .read fun h =>
    match h.node i with
    | some o => .done o
    | none => .blocked "unallocated intrinsic reference"

theorem node_iff : Runs sys (node i) h o t ↔ h.node i = some o ∧ h = t := by
  rw [node,Runs.read_iff]
  cases h.node i with
  | none => exact ⟨fun bad => (by cases bad),fun bad => by cases bad.1⟩
  | some obj => rw [Runs.done_iff,Option.some.injEq]

theorem observe_iff {f : Object → Code S B} :
    Runs sys ((node i).bind f) h out t ↔
    ∃ o, h.node i = some o ∧ Runs sys (f o) h out t := by
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨_,_,read,last⟩
    obtain ⟨seen,rfl⟩ := node_iff.mp read
    exact ⟨_,seen,last⟩
  · rintro ⟨_,seen,last⟩
    exact ⟨_,_,node_iff.mpr ⟨seen,rfl⟩,last⟩

def descriptor (i : ObjectId) (k : Key) : Code S Descriptor :=
  (node i).bind fun o =>
    match o.own k with
    | some d => .done d
    | none => .blocked "missing own property"

theorem descriptor_iff : Runs sys (descriptor i k) h d t ↔ HasSlot h i k d ∧ h = t := by
  rw [descriptor,observe_iff]
  constructor
  · rintro ⟨obj,hit,last⟩
    cases eq : obj.own k <;> rw [eq] at last <;> cases last
    exact ⟨⟨_,hit,eq⟩,rfl⟩
  · rintro ⟨⟨_,hit,slot⟩,rfl⟩
    exact ⟨_,hit,by rw [slot]; exact .done⟩

def present (i : ObjectId) (k : Key) (b : Bool) : Code S Unit :=
  (node i).bind fun o => ensure (decide ((o.own k).isSome = b))

theorem present_iff : Runs sys (present i k b) h () t ↔ Present h i k b ∧ h = t := by
  rw [present,observe_iff]
  constructor
  · rintro ⟨_,seen,ok⟩
    obtain ⟨yes,eq⟩ := ensure_iff.mp ok
    exact ⟨⟨_,seen,of_decide_eq_true yes⟩,eq⟩
  · rintro ⟨⟨_,seen,yes⟩,eq⟩
    exact ⟨_,seen,ensure_iff.mpr ⟨decide_eq_true yes,eq⟩⟩

end JsProof.Test262.IntrinsicPlans
