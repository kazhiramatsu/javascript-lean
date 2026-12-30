import Test262TemporalValueOfBind

/-!
The explicit method call and OrdinaryToPrimitive with number hint both
end at the inherited valueOf. IsLessThan converts the left source operand
first, including the two forms that swap the arguments. Its abrupt
completion precludes any conversion of the other operand.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalValueOf
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key)
open TemporalTypes (Fault TypeErrorInfo)
open TemporalInvalid (Realm Ready)
open TemporalLex (Reader take word string endTest arrow)

variable {S : Type} {r : Realm} {e : Extra} {f : Family} {w t u : World S}
  {ns ks : Names} {env env' : Env} {i : ObjectId} {p : Program} {strict : Bool}

structure Fails (r : Realm) (e : Extra) (w : World S) (i : ObjectId) (t : World S) : Prop where
  read : ∀ call, Get call w.heap i (key "valueOf") (.object i) 2
    (.normal (.object e.method),w.heap)
  callable : r.calls e.method = true
  abrupt : ∀ k : ObjectId → List V → Heap S → Option (Outcome S V),
    enter w.slots .unconditional (.object i) [] w.heap k = some (.typeError,w.heap)
  caught : TemporalTypes.Caught r e.error w t .type

theorem invoke (live : Live r e f w) (h : Ready r w f i) :
    ∃ t, Fails r e w i t ∧ w.extendsHeap t := by
  obtain ⟨_,_,_,_,node⟩ := h
  obtain ⟨proto,base,slot⟩ := live.valueSlot
  obtain ⟨t,caught,ext⟩ := TemporalTypes.caught live.global .type
  refine ⟨t,⟨?_,live.callable,valueOf _ _ _ _,caught⟩,ext⟩
  intro call
  exact ⟨_,Search.parent node rfl rfl (.own base slot),Objects.Read.data⟩

def NoExotic (e : Extra) (w : World S) (i : ObjectId) : Prop :=
  ∀ call, Get call w.heap i (.symbol e.primitiveSymbol) (.object i) 3
    (.normal .undef,w.heap)

theorem ordinary (live : Live r e f w) (h : Ready r w f i) : NoExotic e w i := by
  obtain ⟨_,_,_,_,node⟩ := h
  obtain ⟨a,b,proto,parent,miss,root,none,stop⟩ := live.primitive
  intro call
  exact ⟨_,Search.parent node rfl rfl (.parent proto miss parent (.missing root none stop)),
    Objects.Read.absent⟩

/-- The argument order of IsLessThan and its LeftFirst flag. -/
def operands (x y : ObjectId) : Relation → ObjectId × ObjectId × Bool
  | .lt | .ge => (x,y,true)
  | .gt | .le => (y,x,false)

def first (args : ObjectId × ObjectId × Bool) := if args.2.2 then args.1 else args.2.1

theorem left_first (x y : ObjectId) (op : Relation) : first (operands x y op) = x := by
  cases op <;> rfl

def LessThan (r : Realm) (e : Extra) (w : World S) (args : ObjectId × ObjectId × Bool)
    (t : World S) : Prop :=
  NoExotic e w (first args) ∧ Fails r e w (first args) t

theorem order (live : Live r e f w) (h : Ready r w f i) (j : ObjectId) (op : Relation) :
    ∃ t, LessThan r e w (operands i j op) t ∧ w.extendsHeap t := by
  obtain ⟨t,failed,ext⟩ := invoke live h
  exact ⟨t,by rw [LessThan,left_first]; exact ⟨ordinary live h,failed⟩,ext⟩

end JsProof.Test262.TemporalValueOf
