import FlowKeyedCombineCall

/-!
The expression receives the loop budget from its enclosing script.
For plain literals, reads and constructors the budget is immaterial.
Every declarative expression works with all sufficiently large budgets.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedCombineComposition
open Values Objects Flow.Linear KeyedCombine
open GeneratorMeta (V key flag num)
open ObjectBox (World)
open KeyedGate (Trace)
open KeyedSet (Enough)
variable {s t : KeyedCombine.State} {i j : ObjectId} {v : V} {n : Native}
  {c : Call} {e : KeyedCombine.Expr} {fuel : Nat} {cmd : Cmd}
  {xs ys : List Cmd} {p : KeyedCombine.Program} {strict helpers : Bool}


def value (fuel : Nat) : KeyedCombine.Expr → Plan V
  | .literal d => .done (.primitive d)
  | .localVar x => KeyedTableComposition.atom (.localVar x)
  | .array xs => KeyedTableComposition.literalArray (xs.map Objects.Value.primitive)
  | .construct c init => KeyedTableComposition.constructPlan c init
  | .adder => .read fun s =>
      fetch (ObjectBox.read s.heap (KeyedTable.proto .set) (key "add")) .done
  | .combine c => operation fuel c

theorem value_eq (e : KeyedCombine.Expr) (s : KeyedCombine.State) :
    effect (value 132 e) s = eval s e := by
  cases e with
  | literal => rfl
  | localVar x => exact KeyedTableComposition.atom_eq s (.localVar x)
  | array => exact KeyedTableComposition.literal_eq ..
  | construct => exact KeyedTableComposition.construct_eq ..
  | adder => rw [value,effect,Flow.Linear.lookup,eval];rfl
  | combine => exact operation_eq ..

theorem value_sound (ran : Trace (value fuel e) s v t) : Evaluated s v t e := by
  cases e with
  | combine => exact operation_sound ran
  | _ => exact eval_sound (by rw [← value_eq];exact trace_iff.mp ran)

theorem value_complete (ok : Evaluated s v t e) :
    Enough fun f => Trace (value f e) s v t := by
  cases e with
  | combine => exact operation_complete ok
  | array =>
    refine ⟨0,fun f _ => ?_⟩
    apply trace_iff.mpr
    rw [value,KeyedTableComposition.literal_eq];exact ok
  | construct =>
    exact ⟨0,fun _ _ => KeyedTableComposition.constructed.mpr ok⟩
  | adder =>
    obtain ⟨data,rfl⟩ := ok
    refine ⟨0,fun f _ => ?_⟩
    apply trace_iff.mpr
    rw [value,effect,ClassBoxed.data_iff.mpr data];rfl
  | literal =>
    obtain ⟨rfl,rfl⟩ := ok
    exact ⟨0,fun _ _ => trace_iff.mpr rfl⟩
  | localVar x =>
    obtain ⟨lookup,rfl⟩ := ok
    refine ⟨0,fun _ _ => ?_⟩
    apply trace_iff.mpr
    rw [value,KeyedTableComposition.atom_eq,KeyedTable.value,lookup];rfl

theorem value_iff : (∃ f, Trace (value f e) s v t) ↔ Evaluated s v t e :=
  ⟨fun ⟨_,ran⟩ => value_sound ran,fun ok => (value_complete ok).once⟩

def member (s : KeyedCombine.State) (x : String) (derived : Bool) : Query.Op Bool :=
  fetch (KeyedTable.bound s x) fun i =>
  fetch (target s derived) fun ctor =>
  fetch (ObjectBox.read s.heap ctor (key "prototype")) fun
    | .object proto => fetch (Lineage.contains s.heap i proto) .done
    | _ => .blocked "missing object prototype"

theorem member_eq (s : KeyedCombine.State) (x : String) (derived : Bool) :
    Query.eval (member s x derived) = membership s x derived := by
  rw [member,Query.lookup,membership]
  apply continue_eq;intro _
  rw [Query.lookup]
  apply continue_eq;intro _
  rw [Query.lookup]
  apply continue_eq;intro v
  cases v with
  | object _ => exact Query.read _
  | _ => rfl

def same (s : KeyedCombine.State) (x y : String) : Query.Op Bool :=
  fetch (KeyedTable.bound s x) fun i =>
  fetch (KeyedTable.bound s y) fun j => .done (decide (i = j))

theorem same_eq (s : KeyedCombine.State) (x y : String) :
    Query.eval (same s x y) = identical s x y := by
  rw [same,Query.lookup,identical]
  apply continue_eq;intro _
  rw [Query.lookup];rfl

end JsProof.Test262.KeyedCombineComposition
