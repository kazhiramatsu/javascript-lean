import Test262DateJSONCall
import ObjectDateHint
import ObjectDateISO
import ObjectDateTimeClip
import Test262DateValueSlot

/-!
A fresh Date uses its well-known conversion hook with number preference.
That call dispatches to valueOf. An accepted finite time proceeds to the
same inherited ISO method that the other argument invokes directly.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 19000
namespace JsProof.Test262.DateJSONResult
open Objects Objects.Dates DateJSONCall
open DateJSONRealm (realm)
open GeneratorMeta (V key)
open Values (Number Text)

def start := DateJSONCall.world []
def stamp (n : Int) := start.push (DateRealm.plain realm) (some (.finite n))
def receiver : V := .object 22
def hint := Conversion.Exotic.argument (some .number)

theorem created {n} (valid : (Epoch.finite n).Valid) :
    DateRealm.Created realm start (.finite n) 22 (stamp n) := by
  obtain ⟨absent,node,slot,pres⟩ := start.pushed (DateRealm.plain realm) (some (.finite n))
  have base : DateJSONRealm.Ready start := DateJSONRealm.ready _ _
  exact ⟨rfl,IntrinsicOwn.HasSlot.read base.base.ctor,absent,rfl,⟨node,slot,valid⟩,pres⟩

def internal (n : Int) (h : H) : World State := ⟨h,(stamp n).internal⟩

def ordinaryCall (n : Int) (h : H) : V → V → List V → Option Out
  | .object 18,.object i,[] => do
    let (v,t) ← DateValueSlot.invoke (internal n h) i
    return (.normal v,t.heap)
  | _,_,_ => none

def ordinaryOps (n : Int) : Conversion.Operations State :=
  {DateJSONCall.ops.conv with call := ordinaryCall n}

def methodCall (n : Int) (h : H) : V → V → List V → Option Out
  | .object 9,self,[x] => ToPrimitive.run (ordinaryOps n) h self x
  | .object 17,self,[] => do
    let .normal s ← ISO.run (internal n h) self | none
    return (.normal (.primitive (.text s)),h)
  | _,_,_ => none

def dateOps (n : Int) : ToJSON.Ops State :=
  {DateJSONCall.ops with conv := {DateJSONCall.ops.conv with call := methodCall n}}

theorem primitive (n : Int) :
    ToPrimitive.Steps (ordinaryOps n) (stamp n).heap hint receiver
      (.normal (.primitive (.number (.ofInt n))),(stamp n).heap) :=
  ToPrimitive.run_iff.mp rfl

theorem converted (n : Int) :
    Conversion.Exotic.FromObject (dateOps n).conv (dateOps n).symbol (stamp n).heap 22
      (some .number) (.normal (.primitive (.number (.ofInt n))),(stamp n).heap) :=
  Conversion.Exotic.fromObject_iff.mp rfl

theorem proceeds {n} (valid : (Epoch.finite n).Valid) :
    ToJSON.nonfinite (.primitive (.number (.ofInt n))) = false := by
  have finite := (Number.finiteUnits_iff (.ofInt n)).mp
    (by rw [Number.int_exact (Instant.safe valid)];rfl)
  change (!Number.isFinite (.ofInt n)) = false
  rw [finite]; rfl

def result (s : Text) : V := .primitive (.text s)

theorem invoked {n s} (valid : (Epoch.finite n).Valid)
    (iso : ISO.run (stamp n) receiver = some (.normal s)) :
    ToJSON.Steps (dateOps n) (stamp n).heap receiver (.normal (result s),(stamp n).heap) := by
  refine .nextStep (ToJSON.toObject_iff.mp rfl)
    (.nextStep (converted n) (.inr ⟨proceeds valid,?_⟩))
  refine .nextStep (a := .object 17) (t := (stamp n).heap) rfl (.inl ⟨rfl,?_⟩)
  change methodCall n (stamp n).heap (.object 17) receiver [] = _
  rw [show receiver = .object 22 from rfl,methodCall]
  change ISO.run (stamp n) (.object 22) = some (.normal s) at iso
  rw [show internal n (stamp n).heap = stamp n from rfl,iso]
  rfl

end JsProof.Test262.DateJSONResult
