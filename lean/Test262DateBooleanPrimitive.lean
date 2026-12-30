import Test262DateBooleanRealm
import ObjectBooleanEquality

/-! Default conversion calls the replacement toString. An explicit
number hint would choose the distinct valueOf method instead. A
primitive first result rules out a second attempt. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2100000
namespace JsProof.Test262.DateBoolean
open Objects Dates
open Values (Number)
open GeneratorMeta (key V)
open Dates.CallNow (Reading)
open DateHintRealm (fn symbol)
open Conversion (toStringKey valueOfKey)
open Conversion
open Conversion.Exotic (argument Converts)

structure Methods where
  text : Number
  value : Number
  deriving Lean.ToExpr

def inert : Calls Unit := fun _ _ _ h => (.typeError,h)
def numeric (n : Number) : V := .primitive (.number n)

def functions (p : Methods) : Operations Unit where
  get h i k := Objects.get inert h i k (.object i) 2
  callable _ v := match v with
    | .object j => realm.calls j
    | _ => false
  call h f self args := match f,self,args with
    | .object 20,.object _,[] => some (.normal (numeric p.text),h)
    | .object 21,.object _,[] => some (.normal (numeric p.value),h)
    | _,_,_ => none

def operations (p : Methods) : Operations Unit :=
  {functions p with call := fun h f self args =>
    match f,args with
    | .object 9,[hint] => Dates.ToPrimitive.run (functions p) h self hint
    | _,_ => (functions p).call h f self args}

variable {w : World Unit} {i j : ObjectId} {e : Epoch} {k : Key} {writable : Bool}

theorem inherited (obj : DateRealm.Holds realm w i e)
    (own : IntrinsicOwn.HasSlot w.heap 1 k (.data (.object j) writable false true)) :
    ∀ call, Get call w.heap i k (.object i) 2 (.normal (.object j),w.heap) := by
  obtain ⟨_,node,desc⟩ := own
  exact fun _ => ⟨_,Search.parent obj.node rfl rfl (.own node desc),.data⟩

structure ConversionPath (p : Methods) (h : Heap Unit) (i : ObjectId) : Prop where
  first : Attempts (functions p) h i toStringKey (.normal (some (numeric p.text)),h)
  alternate : Attempts (functions p) h i valueOfKey (.normal (some (numeric p.value)),h)
  preferred : Dates.ToPrimitive.Steps (functions p) h (argument none) (.object i)
    (.normal (numeric p.text),h)
  explicit : Dates.ToPrimitive.Steps (functions p) h (argument (some .number)) (.object i)
    (.normal (numeric p.value),h)
  result : Converts (operations p) symbol h none (.object i) (.normal (numeric p.text),h)

theorem path (h : Ready w) (obj : DateRealm.Holds realm w i e) (p : Methods) :
    ConversionPath p w.heap i := by
  have left : Attempts (functions p) w.heap i toStringKey (.normal (some (numeric p.text)),w.heap) :=
    Attempts.called (out:=(.normal (numeric p.text),w.heap))
      (get_iff.mp (inherited obj h.text inert)) rfl rfl
  have right : Attempts (functions p) w.heap i valueOfKey (.normal (some (numeric p.value)),w.heap) :=
    Attempts.called (out:=(.normal (numeric p.value),w.heap))
      (get_iff.mp (inherited obj h.value inert)) rfl rfl
  have preferred : Dates.ToPrimitive.Steps (functions p) w.heap (argument none) (.object i)
      (.normal (numeric p.text),w.heap) := .methods (p:=.string) rfl (.immediate left)
  have alt : Dates.ToPrimitive.Steps (functions p) w.heap (argument (some .number)) (.object i)
      (.normal (numeric p.value),w.heap) := .methods (p:=.number) rfl (.immediate right)
  exact ⟨left,right,preferred,alt,
    Exotic.FromObject.called (ops:=operations p) (hint:=none) (out:=(.normal (numeric p.text),w.heap))
      (get_iff.mp (inherited obj h.hook inert)) rfl rfl (Dates.ToPrimitive.run_iff.mpr preferred)⟩

theorem same_result (p : Methods) (a : ConversionPath p w.heap i) (b : Bool) :
    ∀ left, LooseBoolean.Steps (operations p) symbol w.heap i left b
      (.normal (LooseBoolean.equal true b p.text),w.heap) := by
  have h := LooseBoolean.Steps.normal (left:=true) (b:=b)
    (fun codecs => LooseBoolean.converted codecs _ _) a.result
  intro left
  cases left
  · exact LooseBoolean.reverse h
  · exact h

end JsProof.Test262.DateBoolean
