import FlowAnnexIterationPull
import FlowClassOrdinarySet
import FlowForInWalk
import Test262FunctionAccess

/-!
Get and Set use the same receiver on the entire prototype walk.
Capture TypeError explicitly, leaving the throwing heap in place.
The declarations are independent of any aliasing of the four slots.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionAccessComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Objects (Object ObjectId Key Heap Calls)
open GeneratorMeta (V key flag num)
open FunctionAccess (Mode Layout Store Field Subject Log Test Query realm property
  receiver invoke readEvent writeEvent outcome)
open AnnexIteration (fire models read_eq)
variable {A B S : Type} {h t u : Store} {k : Field} {a : Layout} {f : Subject}
  {log : Log} {x : V} {p : FunctionAccess.Program} {m : Mode} {strict : Bool}

def set (call : Calls S) (i : ObjectId) (key : Key) (v self : V) (fuel : Nat) :=
  Flow.OrdinaryAccess.set (fire call) i key v self fuel

theorem set_eq (call : Calls S) (i k v self fuel h) :
    effect (set call i k v self fuel) h = Objects.set call h i k v self fuel :=
  implementation_eq (Flow.OrdinaryAccess.set_iff (models call) ..) h

theorem set_iff {call : Calls S} {i key v self fuel h out t} :
    Trace (set call i key v self fuel) h out t ↔
      Objects.Set call h i key v self fuel (out,t) := by
  rw [Trace,trace_iff,set_eq,Objects.set_iff]

def catchType (code : Code S (Objects.Completion A)) : Code S Unit :=
  code.bind fun
    | .typeError => .done ()
    | _ => .blocked "expected TypeError"

theorem catch_iff {code : Code S (Objects.Completion A)} {s t} :
    Trace (catchType code) s () t ↔ Trace code s .typeError t := by
  rw [catchType,bind_iff]
  constructor
  · rintro ⟨out,u,ran,ok⟩
    cases out with
    | typeError =>
      obtain ⟨_,rfl⟩ := done_iff.mp ok
      exact ran
    | _ => rw [Trace,trace_iff] at ok;cases ok
  · intro ok;exact ⟨_,_,ok,done_iff.mpr ⟨rfl,rfl⟩⟩

def getCaught (k : Field) :=
  catchType (AnnexIteration.read invoke 6 (property k) receiver 2)

def setCaught (k : Field) (v : V) :=
  catchType (set invoke 6 (property k) v receiver 2)

theorem getCaught_eq (k h) :
    store (getCaught k) h = FunctionAccess.readThrows h k := by
  rw [getCaught,catchType,store_bind,read_eq,FunctionAccess.readThrows]
  apply continue_eq; rintro ⟨c,t⟩;cases c <;> rfl

theorem setCaught_eq (k v h) :
    store (setCaught k v) h = FunctionAccess.writeThrows h k v := by
  rw [setCaught,catchType,store_bind,set_eq,FunctionAccess.writeThrows]
  apply continue_eq; rintro ⟨c,t⟩;cases c <;> rfl

theorem getter (a f k log) :
    Trace (getCaught k) (realm a f log) () (realm a f (log ++ [readEvent a k])) := by
  rw [getCaught,catch_iff,AnnexIteration.read_iff];exact FunctionAccess.getter ..

theorem setter (a f k log x) :
    Trace (setCaught k x) (realm a f log) () (realm a f (log ++ [writeEvent a k x])) := by
  rw [setCaught,catch_iff,set_iff];exact FunctionAccess.setter ..

end JsProof.Test262.FunctionAccessComposition
