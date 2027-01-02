import FlowKeyedCombineSpread

/-!
A local query inspects the current state without altering it.
Spread, dense array creation and evaluation of the comparison
operand are separated by their actual VM state boundaries.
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


variable {A : Type} {a : A}

def observe (q : KeyedCombine.State → Query.Op A) : Plan A :=
  .read fun s => (isolate () (q s)).bind fun r => .done r.1

theorem observe_eq (q : KeyedCombine.State → Query.Op A) (s : KeyedCombine.State) :
    effect (observe q) s = (Query.eval (q s)).map fun a => (a,s) := by
  rw [observe,effect,Flow.Linear.sequence,isolate_eq,Query.result]
  cases Query.eval (q s) <;> rfl

theorem observe_iff {q : KeyedCombine.State → Query.Op A} :
    Trace (observe q) s a t ↔ Query.eval (q s) = some a ∧ t = s := by
  rw [Trace,trace_iff,observe_eq]
  cases Query.eval (q s) with
  | none => exact ⟨(fun bad => nomatch bad),fun bad => nomatch bad.1⟩
  | some _ =>
    constructor
    · intro eq;cases eq;exact ⟨rfl,rfl⟩
    · rintro ⟨eq,rfl⟩;cases eq;rfl

def object (x : Plan V) : Plan ObjectId :=
  x.bind fun
    | .object i => .done i
    | _ => .blocked "expected object"

theorem object_iff {x : Plan V} :
    Trace (object x) s i t ↔ Trace x s (.object i) t := by
  rw [object,KeyedSchedule.joined]
  constructor
  · rintro ⟨v,u,read,last⟩
    cases v with
    | object j =>
      obtain ⟨rfl,rfl⟩ := KeyedSchedule.finish.mp last;exact read
    | _ => exact False.elim (KeyedSchedule.denied last)
  · intro read;exact ⟨_,_,read,KeyedSchedule.finish.mpr ⟨rfl,rfl⟩⟩

def comparePlan (fuel : Nat) (test expected : KeyedCombine.Expr) : Plan Unit :=
  (object (value fuel test)).bind fun i =>
  (observe fun s => spreadSet s i).bind fun vs =>
  (object (KeyedTableComposition.literalArray vs)).bind fun a =>
  (object (value fuel expected)).bind fun b =>
  (observe fun s => arrayReads s a vs).bind fun _ =>
    observe fun s => arrayReads s b vs

def ComparedAt (fuel : Nat) (s : KeyedCombine.State) (test expected : KeyedCombine.Expr)
    (z : KeyedCombine.State) : Prop :=
  ∃ i t vs a u b, Trace (value fuel test) s (.object i) t ∧ Spread t i vs ∧
    KeyedTable.dense t vs = some (.object a,u) ∧ Trace (value fuel expected) u (.object b) z ∧
    Reads z a vs ∧ Reads z b vs

variable {test expected : KeyedCombine.Expr}

theorem compare_iff :
    Trace (comparePlan fuel test expected) s () t ↔ ComparedAt fuel s test expected t := by
  rw [comparePlan,KeyedSchedule.joined]
  constructor
  · rintro ⟨i,mid,first,r0⟩
    obtain ⟨vs,mid',got,r1⟩ := KeyedSchedule.joined.mp r0
    obtain ⟨spread,eq⟩ := observe_iff.mp got
    subst mid'
    obtain ⟨a,u,dense,r2⟩ := KeyedSchedule.joined.mp r1
    obtain ⟨b,z,other,r3⟩ := KeyedSchedule.joined.mp r2
    obtain ⟨⟨⟩,z',left,right⟩ := KeyedSchedule.joined.mp r3
    obtain ⟨l,eq⟩ := observe_iff.mp left
    subst z'
    obtain ⟨r,eq⟩ := observe_iff.mp right
    subst t
    rw [spread_eq,spread_iff] at spread
    rw [array_eq,reads_iff] at l r
    rw [object_iff,Trace,trace_iff,KeyedTableComposition.literal_eq] at dense
    exact ⟨i,mid,vs,a,u,b,object_iff.mp first,spread,dense,object_iff.mp other,l,r⟩
  · rintro ⟨i,mid,vs,a,u,b,first,spread,dense,other,l,r⟩
    refine ⟨i,mid,object_iff.mpr first,KeyedSchedule.joined.mpr
      ⟨vs,mid,observe_iff.mpr ⟨?_,rfl⟩,KeyedSchedule.joined.mpr
        ⟨a,u,object_iff.mpr ?_,KeyedSchedule.joined.mpr
          ⟨b,t,object_iff.mpr other,KeyedSchedule.joined.mpr
            ⟨(),t,observe_iff.mpr ⟨?_,rfl⟩,observe_iff.mpr ⟨?_,rfl⟩⟩⟩⟩⟩⟩
    · rw [spread_eq,spread_iff];exact spread
    · rw [Trace,trace_iff,KeyedTableComposition.literal_eq];exact dense
    · rw [array_eq,reads_iff];exact l
    · rw [array_eq,reads_iff];exact r

theorem compare_sound (ran : Trace (comparePlan fuel test expected) s () t) :
    Compared s test expected t := by
  obtain ⟨i,mid,vs,a,u,b,first,spread,dense,other,l,r⟩ := compare_iff.mp ran
  exact ⟨i,mid,vs,a,u,b,value_sound first,spread,dense,value_sound other,l,r⟩

theorem compare_complete (ok : Compared s test expected t) :
    Enough fun f => Trace (comparePlan f test expected) s () t := by
  obtain ⟨i,mid,vs,a,u,b,first,spread,dense,other,l,r⟩ := ok
  exact ((value_complete first).combine (value_complete other)).map fun _ pair =>
    compare_iff.mpr ⟨i,mid,vs,a,u,b,pair.1,spread,dense,pair.2,l,r⟩

end JsProof.Test262.KeyedCombineComposition
