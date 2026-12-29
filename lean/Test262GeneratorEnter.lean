import Test262GeneratorPause
import Test262GeneratorMethodState
import Test262GeneratorMetaRealm

/-!
Invoke the normal body of an ordinary function or the first request
to a synchronous generator. FunctionDeclarationInstantiation has
already run when this relation starts. The generator creates an
iterator, inherits next, resumes its suspended activation and returns
a fresh iterator result. The ordinary call returns undefined directly.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.GeneratorEnter
open Values Objects
open GeneratorMeta (V key unpack repack guarded)
open GeneratorControl (Flow)
open GeneratorMethod (Reply)

variable {S : Type}

structure Ticket (S : Type) where
  h : Heap S
  nextFn : ObjectId
  receiver : ObjectId

def stage (h : Heap S) : Ticket S :=
  let (fn,h) := h.allocate {}
  let (shared,h) := h.allocate {properties := [(key "next",.data (.object fn) true false true)]}
  let (proto,h) := h.allocate {prototype:=some shared}
  let (i,h) := h.allocate {prototype:=some proto}
  ⟨h,fn,i⟩

theorem retained (h : Heap S) : (stage h).h.extra = h.extra := rfl

theorem preserved {h : Heap S} {i o} (ok : h.node i = some o) :
    (stage h).h.node i = some o :=
  Heap.allocate_preserves (Heap.allocate_preserves
    (Heap.allocate_preserves (Heap.allocate_preserves ok _) _) _) _

abbrev Body (S : Type) := Heap S → Option (Heap S)
def host (f : Body S) (h : Heap S) (_ : Unit) : Option (V × Heap S) := do
  return (.undef,← f h)

def program : Flow Unit := .perform () fun _ => .stop .normal
def ready (t : Ticket S) : GeneratorPause.State Unit (Heap S) := ⟨.start program,t.h⟩
def make (h : Heap S) (v : V) (b : Bool) := h.allocate (Reply.object ⟨v,b⟩)
def calls : Calls S := fun _ _ _ s => (.typeError,s)

/-- The lookup is a theorem, so no per-call search is needed
during replay. The fresh receiver and both prototype links are proved. -/
theorem accessed (h : Heap S) (call : Calls S) :
    let t := stage h
    Get call t.h t.receiver (key "next") (.object t.receiver) 3
      (.normal (.object t.nextFn),t.h) := by
  let f := h.allocate {}
  let base := f.2.allocate {properties := [(key "next",.data (.object f.1) true false true)]}
  let p := base.2.allocate {prototype:=some base.1}
  refine ⟨some ⟨base.1,.data (.object f.1) true false true⟩,?_,.data⟩
  exact .parent (p.2.node_allocate {prototype:=some p.1}) rfl rfl
    (.parent (Heap.allocate_preserves (base.2.node_allocate {prototype:=some base.1}) _) rfl rfl
      (.own (Heap.allocate_preserves (Heap.allocate_preserves (f.2.node_allocate
        {properties := [(key "next",.data (.object f.1) true false true)]}) _) _) rfl))

def complete (f : Body S) (h : Heap S) : Option (Heap S) := do
  let r := stage h
  let u ← f r.h
  return (make u .undef true).2

def run (generator : Bool) (f : Body S) (h : Heap S) :=
  if generator then complete f h else f h

def Resumed (f : Body S) (t : Ticket S) (u : Heap S) :=
  let result := make u .undef true
  Generator.Resumed (GeneratorPause.ops (host f) make .undef t.receiver)
    (ready t) () (.object t.receiver) (.normal result.1,⟨.closed,result.2⟩)

theorem invoked {f : Body S} {t u} (ok : f t.h = some u) : Resumed f t u := by
  apply (GeneratorPause.resumed_iff _).mpr
  have did : host f t.h () = some (.undef,u) := by rw [host,ok];rfl
  exact ⟨_,GeneratorControl.Trace.step did .stop,rfl⟩

inductive Ran (f : Body S) (h : Heap S) : Bool → Heap S → Prop where
  | ordinary : f h = some u → Ran f h false u
  | generator (u : Heap S) :
    Get calls (stage h).h (stage h).receiver (key "next") (.object (stage h).receiver) 3
      (.normal (.object (stage h).nextFn),(stage h).h) →
    f (stage h).h = some u → Resumed f (stage h) u →
    Ran f h true (make u .undef true).2

theorem ran {f : Body S} {b h t} (ok : run b f h = some t) : Ran f h b t := by
  cases b with
  | false => exact .ordinary ok
  | true =>
    rw [run,ite_eq_left rfl,complete] at ok
    obtain ⟨_,step,ok⟩ := unpack ok
    cases ok
    exact .generator _ (accessed _ _) step (invoked step)

end JsProof.Test262.GeneratorEnter
