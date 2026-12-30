import Test262IntlLocaleConvertRealm

/-!
A throwing conversion preempts any options processing. The actual error object is newly allocated from CustomError, reaches the constructor property via the instance prototype, and passes the Test262 assert.throws identity check. All previous allocations are carried through the next iteration.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLocaleConvert
open Values Objects


open IntlConstruction (ctor proto)
open Strings.Factory (instanceNode)

structure Cursor where
  tail : List Object := []
  past : Trace := []

def Cursor.heap (s : Cursor) := frame s.tail s.past
def one := ConstructorRealm.instanceObject proto

def Trial.allocations : Trial → List Object
  | .skipGet | .skipCall => [one,plain,instanceNode 12]
  | _ => [one,instanceNode 12]

def Trial.advance (x : Trial) (s : Cursor) : Cursor :=
  ⟨s.tail ++ x.allocations,x.events.reverse ++ s.past⟩

theorem advanced (x : Trial) (s : Cursor) : x.after s.heap = (x.advance s).heap := by
  cases x <;>
    simp only [Trial.after,Trial.beforeError,Trial.advance,Trial.allocations,Cursor.heap,
      frame,beginAt,Heap.allocate,List.append_assoc,one,List.cons_append,List.nil_append]

theorem allocated (s : Cursor) :
    Intl.instanceAt properties fallback ctor s.heap =
      some (.normal s.heap.nodes.length,beginAt s.heap) := rfl

structure Processed (x : Trial) (s t : Cursor) : Prop where
  input : s.heap.node x.receiver = some x.literal
  allocated : Intl.instanceAt properties fallback ctor s.heap =
      some (.normal s.heap.nodes.length,beginAt s.heap)
  converted : Conversion.Exotic.Converts conversion symbol (beginAt s.heap) (some .string)
    (.object x.receiver) (.throwValue (.object (x.error s.heap)),t.heap)
  blocked : ∀ (A : Type) codec options (next : Intl.LocaleConvert.Next Trace A),
    Intl.LocaleConvert.construct properties fallback ctor (strings codec) (fun _ => none)
      x.receiver options s.heap next =
      some (.throwValue (.object (x.error s.heap)),t.heap)
  constructor : Strings.Factory.Entered reject keys (x.beforeError s.heap) custom
    (x.error s.heap) t.heap
  recognized : Get reject t.heap (x.error s.heap) keys.constructor (.object (x.error s.heap)) 3
    (.normal (.object custom),t.heap)
  trace : t.past = x.events.reverse ++ s.past
  appended : t.tail = s.tail ++ x.allocations

theorem processed (x : Trial) (s : Cursor) : Processed x s (x.advance s) := by
  refine ⟨?_,allocated _,?_,?_,?_,?_,rfl,rfl⟩
  · cases x <;> rfl
  · rw [← advanced]
    exact converted x s.tail s.past
  · intro A codec options next
    rw [← advanced]
    exact Intl.LocaleConvert.abrupt (allocated s) rfl (converted x s.tail s.past) options next
  · rw [← advanced]
    apply Strings.Factory.enter_iff.mp
    cases x <;> rfl
  · rw [← advanced]
    have made : (x.after s.heap).node (x.error s.heap) = some (instanceNode 12) :=
      Heap.node_allocate _ _
    have back : (x.after s.heap).node 12 =
        some (Strings.Factory.prototypeNode keys 0 custom) := by cases x <;> rfl
    exact ⟨some ⟨12,.data (.object custom) true false true⟩,
      .parent made rfl rfl (.own back rfl),.data⟩

inductive Runs : List Trial → Cursor → Cursor → Prop where
  | done : Runs [] s s
  | more : Processed x s t → Runs xs t u → Runs (x::xs) s u

def finish (s : Cursor) (xs : List Trial) := xs.foldl (fun c x => x.advance c) s

theorem runs (xs : List Trial) (s : Cursor) : Runs xs s (finish s xs) := by
  induction xs generalizing s with
  | nil => exact .done
  | cons x xs ih => exact .more (processed x s) (ih _)

end JsProof.Test262.IntlLocaleConvert
