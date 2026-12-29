import Test262IntegrityHandler
import Test262ClassError
import Test262PrototypeGuards

/-! One of three bodies in a preventExtensions trap. Refusal and
claiming success without closing the target both fail at the Object API,
but only refusal returns a normal false internal result. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.PreventAbrupt
open Objects
open IntegrityHandler (target handler trap proxy plain)
open Integrity (Mutation)

abbrev World := Heap Unit

def testCtor := 5
def testProto := 6

def initial : World :=
  ⟨IntegrityHandler.nodes .preventExtensions plain ++
    [Classes.errorConstructor testProto,Classes.errorPrototype testCtor],()⟩

def raised := initial.allocate (Classes.errorInstance testProto [])

inductive Response where
  | returns (b : Bool)
  | raises
  deriving Repr, Lean.ToExpr

def reply (r : Response) (h : World) (fn receiver arg : ObjectId) : Outcome Unit Bool :=
  if !IntegrityHandler.receives fn receiver arg then (.typeError,h)
  else match r with
    | .returns b => (.normal b,h)
    | .raises =>
      let (i,t) := h.allocate (Classes.errorInstance testProto [])
      (.throwValue (.object i),t)

def hooks (r : Response) : Integrity.Proxy.Hooks Unit where
  base := IntegrityHandler.base
  prevent := reply r
  extensible h _ _ _ := (.typeError,h)
  define h _ _ _ _ _ := (.typeError,h)

def ops (r : Response) := Integrity.Proxy.ops (hooks r)

theorem handled (r : Response) :
    (hooks r).base.lookup initial handler .preventExtensions =
      (.normal (some trap),initial) ∧
    initial.node target = some plain ∧ plain.extensible = true :=
  ⟨rfl,rfl,rfl⟩

theorem refusal (a : Mutation) :
    (ops (.returns false)).prevent initial proxy = some (.normal false,initial) ∧
    a.run (ops (.returns false)) initial proxy = some (.typeError,initial) :=
  ⟨rfl,Mutation.refused rfl a⟩

theorem invalid_claim (a : Mutation) :
    (ops (.returns true)).prevent initial proxy = some (.typeError,initial) ∧
    a.run (ops (.returns true)) initial proxy = some (.typeError,initial) :=
  ⟨rfl,Mutation.failed rfl a⟩

theorem abrupt (a : Mutation) :
    (ops .raises).prevent initial proxy = some (.throwValue (.object raised.1),raised.2) ∧
    a.run (ops .raises) initial proxy = some (.throwValue (.object raised.1),raised.2) :=
  ⟨rfl,Mutation.thrown rfl a⟩

theorem error_instance :
    initial.node raised.1 = none ∧
    raised.2.node raised.1 = some (Classes.errorInstance testProto []) ∧
    raised.2.node target = initial.node target ∧
    (∀ call, Get call raised.2 raised.1 Classes.constructorKey (.object raised.1) 2
      (.normal (.object testCtor),raised.2)) ∧
    (∀ call, Get call raised.2 raised.1 Classes.messageKey (.object raised.1) 1
      (.normal (.primitive (.text [])),raised.2)) :=
  ⟨rfl,rfl,rfl,fun _ => get_iff.mpr rfl,fun _ => get_iff.mpr rfl⟩

end JsProof.Test262.PreventAbrupt
