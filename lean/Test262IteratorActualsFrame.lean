import Test262IteratorActualsRead

/-!
ECMA-262 (2025) §10.4.4. All three formals have distinct names
and supplied arguments. Linked bindings and ordinary descriptors
hold the same current value at observable boundaries. The symbol
is the realm's actual iterator key. Callee is outside this projection.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorActuals
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum)
open Iteration
open Indexed (Cursor)
open IteratorObjects (iteratorKey nextKey accepts)
open IteratorResult (doneKey valueKey)
open IteratorPlan (staticRead)
open StringScripts (World proto getter)
open BoxedBrand (link)
open IteratorIndexed (State Method initial invoke base layout move ordinary replace observe)
open Objects.Arguments (Binding visible)
open Assign (lengthKey indexKey)

structure Params where
  a : Binding
  b : Binding
  c : Binding

def Params.atName (p : Params) : Formal → Binding
  | .a => p.a
  | .b => p.b
  | .c => p.c

def Params.set (p : Params) (x : Formal) (v : V) : Params :=
  let b := {(p.atName x) with value := v}
  match x with
  | .a => {p with a := b}
  | .b => {p with b := b}
  | .c => {p with c := b}

def Params.sync (p : Params) (i : Nat) (v : V) : Params :=
  let put := fun x => if (p.atName x).linked then p.set x v else p
  match i with
  | 0 => put .a
  | 1 => put .b
  | 2 => put .c
  | _ => p

theorem updated (p : Params) (x : Formal) (v : V) :
    ((p.set x v).atName x).value = v ∧
      ((p.set x v).atName x).linked = (p.atName x).linked := by
  cases x <;> exact ⟨rfl,rfl⟩

theorem assigned (p : Params) (x : Formal) (v : V) :
    (p.sync x.index v).atName x =
      if (p.atName x).linked then ⟨v,true⟩ else p.atName x := by
  obtain ⟨⟨_,a⟩,⟨_,b⟩,⟨_,c⟩⟩ := p
  cases x with
  | a => cases a <;> rfl
  | b => cases b <;> rfl
  | c => cases c <;> rfl

theorem aliases (p : Params) (x : Formal) (v : V) (o : Object) :
    (p.sync x.index v).atName x =
      (p.atName x).sync ((o.put (indexKey x.index) (.fresh v)).own (indexKey x.index)) := by
  rw [assigned,Object.own_put]
  obtain ⟨val,linked⟩ := p.atName x
  cases linked <;> rfl

theorem outside (p : Params) (n : Nat) (v : V) : p.sync (n+3) v = p := rfl

def Program.params (p : Program) : Params :=
  ⟨⟨.primitive p.a,!p.strict⟩,⟨.primitive p.b,!p.strict⟩,⟨.primitive p.c,!p.strict⟩⟩

def Program.args (p : Program) : Object :=
  (visible 0 [.primitive p.a,.primitive p.b,.primitive p.c]).put iteratorKey (link base.valuesId)

theorem methods (p : Program) :
    p.args.own iteratorKey = some (Descriptor.data (.object base.valuesId) true false true) ∧
      p.args.own lengthKey = some (Objects.Arguments.size 3) := by
  refine ⟨Object.own_put ..,?_⟩
  rw [Program.args,Object.own_put_other _ (show lengthKey ≠ iteratorKey by intro e;cases e)]
  exact Objects.Arguments.initial_length ..

theorem materialized (p : Program) (x : Formal) :
    p.args.own (indexKey x.index) = some (.fresh (p.params.atName x).value) ∧
      (p.params.atName x).linked = !p.strict := by
  cases x <;> exact ⟨rfl,rfl⟩

structure Frame where
  params : Params
  state : State

def Frame.heap (f : Frame) := f.state.active.heap
def Frame.receiver (f : Frame) := f.state.src

def mapped (o : Object) (p : Params) (x : Formal) : Bool :=
  let b := p.atName x
  !b.linked || decide (o.own (indexKey x.index) = some (.fresh b.value))

def coherent (f : Frame) : Bool :=
  match f.heap.node f.receiver with
  | some o => mapped o f.params .a && mapped o f.params .b && mapped o f.params .c
  | none => false

theorem materialized_read {f : Frame} (ok : coherent f = true) (x : Formal)
    (live : (f.params.atName x).linked = true) :
    ∃ o, f.heap.node f.receiver = some o ∧
      o.own (indexKey x.index) = some (.fresh (f.params.atName x).value) ∧
      (∀ call, Get call f.heap f.receiver (indexKey x.index) (.object f.receiver) 1
        (.normal (f.params.atName x).value,f.heap)) := by
  unfold coherent at ok
  cases hit : f.heap.node f.receiver <;> rw [hit] at ok
  case none => cases ok
  case some o =>
    obtain ⟨ab,c⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ab
    have yes : mapped o f.params x = true := by cases x <;> assumption
    unfold mapped at yes
    dsimp only at yes
    rw [live] at yes
    have own : o.own (indexKey x.index) = some (.fresh (f.params.atName x).value) :=
      of_decide_eq_true yes
    exact ⟨_,rfl,own,fun _ => ⟨_,.own hit own,.data⟩⟩

def setup (p : Program) : Option Frame := do
  let (i,h) := initial.allocate p.args
  let s ← invoke h false i .symbol
  return ⟨p.params,s⟩

theorem prepared {p f} (ok : setup p = some f) :
    f.params = p.params ∧ f.heap.node f.receiver = some p.args ∧
      f.state.active.cursor.source = some f.receiver ∧ f.state.active.cursor.index = 0 ∧
      f.state.active.cursor.kind = .value := by
  obtain ⟨s,made,eq⟩ := unpack ok
  cases eq
  obtain ⟨_,_,rfl,_⟩ := IteratorIndexed.invoked made
  exact ⟨rfl,Heap.allocate_preserves (initial.node_allocate p.args) _,rfl,rfl,rfl⟩
end JsProof.Test262.IteratorActuals
