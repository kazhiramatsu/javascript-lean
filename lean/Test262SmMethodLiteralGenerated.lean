import Test262SmMethodLiteralGenerate
import ObjectCallSequence

/-!
Each generated method gets a distinct function identity. Install on the same ordinary object, then read the actual method and call with the object as receiver. The final bar method is independent. Both loops use the same proved decimal spelling, with no evaluation of generated source outside this closed language.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmMethodLiteral
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken booleanToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open Objects.Iteration
open SmClassMembers (held same endCheck dataFn dataFn_iff)
open SmSuperSpread (number cls method method_iff)
open SmClassPrototype (verify verify_iff)

open SmTargetCall (Rounds)
open Arrays (maxLength)
namespace Generated

def closure (title : Text) : Object :=
  {prototype:=some 1, properties:=[hidden "length" (num 0),
    hidden "name" (.primitive (.text title))]}

def extend (h : Store) (o : Object) (title : Text) :=
  (h.allocate (closure title)).2.setNode 4 o

def heap : Nat → Store
  | 0 => (FunctionNew.start.allocate base).2
  | i+1 => extend (heap i) (table (i+1)) (label i)

def evaluated (n : Nat) := extend (heap n) (finishTable n) (ascii "bar")

theorem size (n : Nat) : (heap n).nodes.length = n+5 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [heap,extend,Heap.setNode,Heap.allocate,List.length_set,List.length_append,
      List.length_cons,List.length_nil,ih]

theorem target (n : Nat) : (heap n).node 4 = some (table n) := by
  induction n with
  | zero => rfl
  | succ n ih => exact Heap.node_setNode (Heap.allocate_preserves ih _) _

theorem fresh {n} (title : Text) (o : Object) :
    (heap n).node (n+5) = none ∧ (extend (heap n) o title).node (n+5) = some (closure title) := by
  rw [← size n]
  refine ⟨(heap n).allocate_fresh (closure title),?_⟩
  unfold extend
  rw [Heap.node_setNode_other _ (Nat.ne_of_gt (Heap.node_lt (target n)))]
  exact (heap n).node_allocate _

theorem present {i n : Nat} (live : i < n) :
    (heap n).node (i+5) = some (closure (label i)) := by
  induction n with
  | zero => cases live
  | succ n ih =>
    by_cases same : i = n
    · cases same; exact (fresh _ _).2
    have lt := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ live) same
    unfold heap extend
    have ne : i+5 ≠ 4 := Nat.ne_of_gt (Nat.le_add_left 5 i)
    rw [Heap.node_setNode_other _ ne]
    exact Heap.allocate_preserves (ih lt) _

def Defines (i : Nat) (prior : Store) (k : Key) (title : Text) (t : Store) :=
  prior.node (i+5) = none ∧ t.node (i+5) = some (closure title) ∧
    Objects.Properties.Applies .object (prior.allocate (closure title)).2 4 k (.full (cell i))
      (.normal (.object 4),t)

theorem defines {i : Nat} (small : i < maxLength) :
    Defines i (heap i) (name i) (label i) (heap (i+1)) :=
  ⟨(fresh (n:=i) (label i) (table (i+1))).1,(fresh _ _).2,
    .write (Heap.allocate_preserves (target i) _) (applied small)⟩

theorem final_defined (n : Nat) :
    Defines n (heap n) finalName (ascii "bar") (evaluated n) :=
  ⟨(fresh (n:=n) (ascii "bar") (finishTable n)).1,(fresh _ _).2,
    .write (Heap.allocate_preserves (target n) _) (last n)⟩

def answer (n id : Nat) : Option V :=
  if id = n+5 then some (str "all ok")
  else if 5 ≤ id ∧ id < n+5 then some (str "ok") else none

def ops (n : Nat) : Invocation.Operations Unit where
  realm := ⟨0,fun _ => none,fun s _ _ => s⟩
  get h i k self := Objects.get deny h i k self 1
  callable _ i := (answer n i).isSome
  call h i self xs := do
    guard (self = .object 4 ∧ xs = [])
    pure (.normal (← answer n i),h)

def Called (n i : Nat) (k : Key) (title : Text) (expected : V) :=
  let h := evaluated n
  h.node (i+5) = some (closure title) ∧
    Get deny h 4 k (.object 4) 1 (.normal (.object (i+5)),h) ∧
    Invocation.Invoked (ops n) h (.object 4) k [] (.normal expected,h)

theorem call {n i k title expected} (fn : (evaluated n).node (i+5) = some (closure title))
    (field : (finishTable n).own k = some (cell i)) (body : answer n (i+5) = some expected) :
    Called n i k title expected := by
  have obj : (evaluated n).node 4 = some (finishTable n) :=
    Heap.node_setNode (Heap.allocate_preserves (target n) _) _
  have read : Get deny (evaluated n) 4 k (.object 4) 1 (.normal (.object (i+5)),evaluated n) :=
    ⟨_,.own obj field,.data⟩
  refine ⟨fn,read,.method (fn:=.object (i+5)) (t:=evaluated n) (.property rfl (get_iff.mp read))
    (.called ?_ ?_)⟩
  · change (answer n (i+5)).isSome = true
    rw [body];rfl
  · exact repack (held (show Objects.Value.object 4 = .object 4 ∧
      ([] : List V) = [] from ⟨rfl,rfl⟩)) (repack body rfl)

theorem member {i n : Nat} (limit : n ≤ maxLength) (live : i < n) :
    Called n i (name i) (label i) (str "ok") := by
  apply call
  · unfold evaluated extend
    rw [Heap.node_setNode_other _ (show i+5 ≠ 4 from Nat.ne_of_gt (Nat.le_add_left 5 i))]
    exact Heap.allocate_preserves (present live) _
  · unfold finishTable
    rw [Object.own_put_other _ (Ne.symm (final_distinct i)),
      indexed (Nat.lt_of_lt_of_le live limit) limit,ite_eq_left live]
  · have lt := Nat.add_lt_add_right live 5
    rw [answer,ite_eq_right (Nat.ne_of_lt lt),ite_eq_left (And.intro (Nat.le_add_left 5 i) lt)]

theorem closing (n : Nat) : Called n n finalName (ascii "bar") (str "all ok") :=
  call (final_defined n).2.1 (Object.own_put _ _ _) (by rw [answer,ite_eq_left rfl])

def Check (n i : Nat) (before after : Store) :=
  render (.ofNat i) = some (NumberText.digits i) ∧
  Called n i (name i) (label i) (str "ok") ∧ before = evaluated n ∧ after = before

structure Executed (n : Nat) : Prop where
  emitted : Rounds n Emit 0 n literalStart (code n)
  parsed : Literal n (literal n)
  methods : ∀ i, i < n → Defines i (heap i) (name i) (label i) (heap (i+1))
  closing : Defines n (heap n) finalName (ascii "bar") (evaluated n)
  loop : Rounds n (Check n) 0 n (evaluated n) (evaluated n)
  bar : Called n n finalName (ascii "bar") (str "all ok")

theorem executed {n} (limit : n ≤ maxLength) : Executed n := by
  refine ⟨emitted limit,formed limit,fun _ live => defines (Nat.lt_of_lt_of_le live limit),
    final_defined n,?_,closing n⟩
  exact rounds (fun _ => evaluated n) n limit fun _ live =>
    ⟨(decimal (Nat.lt_of_lt_of_le live limit)).1,member limit live,rfl,rfl⟩

end Generated

end JsProof.Test262.SmMethodLiteral
