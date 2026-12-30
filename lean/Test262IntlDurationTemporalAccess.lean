import ObjectToDescriptor
import Test262IntrinsicOwnMaterialize
import ObjectIntlDurationAccessor
import ObjectIntlResultEntries

/-!
Build the ten configurable getters of the Duration prototype. Check the descriptor-object allocation used by notSameValue, convert the partial replacement descriptor, validate the update and retain the unmodified attributes. Fresh temporary descriptors have no observable identity after their assertion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationTemporal
open Values Objects


open Intl.Duration (Axis)
open Intl.Duration.Render.Helper (table)
open Intl.Options (field ascii)
open Properties (validate Allowed)
open IntrinsicOwn (getOwnDescriptor Fresh returned)

def tag : Axis → Nat
  | .years => 0 | .months => 1 | .weeks => 2 | .days => 3 | .hours => 4
  | .minutes => 5 | .seconds => 6 | .milliseconds => 7 | .microseconds => 8 | .nanoseconds => 9

def original (k : Axis) := Descriptor.accessor (some (tag k+1)) none false true
def replacement (k : Axis) := Descriptor.accessor (some (tag k+11)) none false true
def shape (k : Axis) : Properties.Fields := {getter:=some (some (tag k+11))}
def key (k : Axis) := field k.name

def loadAll (des : Axis → Descriptor) :=
  table.foldl (fun (o : Object) k => o.put (key k) (des k)) {}

def switched (o : Object) (k : Axis) := o.put (key k) (replacement k)
def prototype := loadAll original
def poisoned := table.foldl switched prototype

def bag (k : Axis) : Heap Unit :=
  ⟨[{},({prototype:=some 0} : Object).put Properties.Field.getter.key
    (.fresh (.object (tag k+11)))],()⟩

def operations (k : Axis) : Properties.Hooks Unit :=
  ⟨fun _ _ _ h => (.typeError,h),fun _ i => decide (i = tag k+11)⟩

theorem converted (k : Axis) :
    Properties.Converts (operations k) 1 2 (bag k) {} Properties.order (.normal (shape k),bag k) := by
  apply Properties.convert_iff.mp
  cases k <;> rfl

structure Rewrite (o : Object) (k : Axis) : Prop where
  present : o.own (key k) = some (original k)
  check : ∀ (h : Heap Unit) i proto, h.node i = some o →
    ∃ j t, getOwnDescriptor h i proto (key k) = some (.normal (.object j),t) ∧
      Fresh h t proto j (original k) ∧ Objects.Value.object j ≠ .undef
  converted : Properties.Converts (operations k) 1 2 (bag k) {} Properties.order
    (.normal (shape k),bag k)
  permitted : Allowed o.extensible (o.own (key k)) (shape k) (replacement k)
  result : (switched o k).own (key k) = some (replacement k)

inductive RewriteAll : Object → List Axis → Object → Prop where
  | done : RewriteAll o [] o
  | next : Rewrite o k → RewriteAll (switched o k) ks v → RewriteAll o (k::ks) v

def legal (o : Object) : List Axis → Bool
  | [] => true
  | k::ks => decide (o.own (key k) = some (original k)) && legal (switched o k) ks

theorem rewriting {o : Object} {ks : List Axis} (yes : legal o ks = true) :
    RewriteAll o ks (ks.foldl switched o) := by
  induction ks generalizing o with
  | nil => exact .done
  | cons k ks ih =>
    rw [legal,Bool.and_eq_true,decide_eq_true_eq] at yes
    refine .next ⟨yes.1,?_,converted k,?_,Object.own_put ..⟩ (ih yes.2)
    · intro h i proto node
      obtain ⟨j,t,read,fresh⟩ := returned node yes.1 proto
      exact ⟨j,t,read,fresh,by intro bad;cases bad⟩
    · rw [yes.1]
      apply Properties.validate_iff.mp
      rfl

def ids := table.map (fun k => Objects.Value.primitive (.text (ascii k.name)))
def listStore : Heap Unit := ⟨[{},ArrayJoin.Dense.array id ids],()⟩

theorem rewrites : Intl.ResultTable.Readable listStore 1 ids ∧ RewriteAll prototype table poisoned :=
  ⟨Iteration.Indexed.Literal.dense _ (show listStore.node 1 = some (ArrayJoin.Dense.array id ids)
    from rfl) (by decide),rewriting (by kernel_rfl)⟩

theorem replaced (k : Axis) : poisoned.own (key k) = some (replacement k) := by
  cases k <;> kernel_rfl

end JsProof.Test262.IntlDurationTemporal
