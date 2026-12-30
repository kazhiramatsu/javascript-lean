import Test262SmSuperDepthDescent
import Test262SmSuperDepthShort

/-!
Lift an arbitrary non-constructor lookup from the base through the anonymous class prototypes. Follow both positive lookups and the missing write target until the fresh receiver acquires its own flag.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperDepth
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open SuperMethod (Scope Environment seek FoundMethod)
open Compound.Property (Hooks Expression)
open SmSuperAccess (constant hooks)
open SmSuperDelete (Finds receiver enter stack)
open Objects.Iteration
open SmSuperHome (Creates creates putMethod)
open SmSuperDelete (ctor superCall method same endCheck)
open SmSuperDispatch (number)
open SmSuperSpread (cls)
open SmTargetCall (loopHead counter)
open SmSuperHome (construct dispatch)
variable {h : Store} {n p target : Nat} {v : Text}
def field := key "baseCalled"
def payload (v : Text) := Value.primitive (.text v)
def written (p : Nat) := (SmSuperDelete.receiver p).put field (.fresh (flag true))
def finalHeap (h : Store) (p : Nat) := (enter h p).setNode h.nodes.length (written p)

theorem Chain.look {k f j} (s : Chain v h n p)
    (other : k ≠ key "constructor")
    (base : ∀ t, Chain v t 0 6 → Search t 6 k j f) :
    Search h p k (j+n) f := by
  induction s with
  | start obj a b c => exact base _ (.start obj a b c)
  | @layer n par p sub a b ih =>
    refine .parent a ?_ rfl ih
    exact Object.own_put_other ({prototype:=some par} : Object) other
      (.data (.object (p+1)) true false true)

theorem Chain.member (s : Chain v h n p) :
    Search h p testKey (1+n) (some ⟨6,ClassDefinition.method 8⟩) := by
  apply s.look (by decide)
  intro t atBase
  cases atBase with
  | start _ a _ _ => exact .own a rfl

theorem Chain.label (s : Chain v h n p) :
    Search h p (key "x") (1+n) (some ⟨6,.fresh (payload v)⟩) := by
  apply s.look (by decide)
  intro t atBase
  cases atBase with
  | start _ a _ _ => exact .own a rfl

theorem Chain.absent (s : Chain v h n p) :
    Search h p field (2+n) none := by
  apply s.look (by decide)
  intro t atBase
  cases atBase with
  | start obj a _ _ => exact .parent a rfl rfl (.missing obj rfl rfl)

structure Executed (v : Text) (h : Store) (n p : Nat) : Prop where
  allocation : Constructed h n p
  selected : Finds (enter h p) h.nodes.length "testChain" 8 (1+n+1)
  write : Objects.Set deny (enter h p) h.nodes.length field (flag true) (.object h.nodes.length)
    (2+n+1) (.normal true,finalHeap h p)
  kept : Preserves h (finalHeap h p)
  layout : (finalHeap h p).node h.nodes.length = some (written p)
  called : Seen (finalHeap h p) h.nodes.length "baseCalled"
  inherited : Get deny (finalHeap h p) h.nodes.length (key "x") (.object h.nodes.length)
    (1+n+1) (.normal (payload v),finalHeap h p)

theorem Chain.executed (s : Chain v h n p) : Executed v h n p := by
  have born := s.constructed
  have before := s.frame born.previous
  have kept : Preserves h (finalHeap h p) := by
    intro i o found
    have lt := Heap.node_lt found
    rw [finalHeap,Heap.node_setNode_other _ (Nat.ne_of_lt lt)]
    exact born.previous _ _ found
  have hit : (finalHeap h p).node h.nodes.length = some (written p) :=
    Heap.node_setNode born.receiver _
  exact ⟨born,
    ⟨_,.parent born.receiver rfl rfl before.member,.data⟩,
    ⟨_,.parent born.receiver rfl rfl before.absent,.absent (.create born.receiver rfl rfl)⟩,
    kept,hit,⟨_,.own hit rfl,.data⟩,⟨_,.parent hit rfl rfl (s.frame kept).label,.data⟩⟩

end JsProof.Test262.SmSuperDepth
