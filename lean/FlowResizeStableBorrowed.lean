import FlowResizeStableArray

/-! Declaration lookup and the helper's choice of method must agree
with the parsed script. The same comparison runs inside the logical
sequence and in the physical witness, with a unique returned trail. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeStable
open IteratorStable (Handler Query Expected Context converted increment collected resultId)
open IteratorResizeCallback (State Memory initial callbackId concrete)
open IteratorRegrow (Views)
open IteratorResize (Buffer Image Region)
open Flow.Linear (Code machine effect fetch require require_iff insist test isolate)
open Flow (Runs)
open Objects.ArrayCallback (Method Trail)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open Objects.Iteration
open Values (Datum)
open GeneratorMeta (V)
open TypedArrayResize (format)
open DataViewFlow (Trace)
variable {q : Query} {m : Method} {fn : Handler} {c : Context} {vs : Views}
  {s : Buffer} {e : Element} {le big : Bool} {b : Block}
  {i n : Nat} {v : V} {h t : Memory} {out : Trail IteratorResizeCallback.State}
open IteratorStable (Inspected)
open TypedArrayFactoryComposition (required)

def Inspect (c : Context) (e : Element) (le : Bool) (s : Buffer) (b : Block) (q : Query) :=
  Image e le s b ∧ q.fn ∈ c.functions ∧ q.isArray = c.array ∧
  q.length c.views s = ((c.views.get q.view).record e b).length.getD 0 ∧
  ∃ out, Compared (call q c.views s (format e).big) q out ∧
    ∀ ev, ev ∈ out.events → Located q c.views s e le b ev

theorem inspect_iff : Inspect c e le s b q ↔ Inspected c e le s b q := by
  constructor
  · rintro ⟨image,fn,mode,len,out,ran,seen⟩
    exact ⟨image,fn,mode,len,out,calls_iff.mp ran,fun ev mem => located_iff.mp (seen ev mem)⟩
  · rintro ⟨image,fn,mode,len,out,ran,seen⟩
    exact ⟨image,fn,mode,len,out,calls_iff.mpr ran,fun ev mem => located_iff.mpr (seen ev mem)⟩

def borrowed (c : Context) (e : Element) (s : Buffer) (q : Query) : Code Unit Unit :=
  require (q.fn ∈ c.functions) <| require (q.isArray = c.array) <|
    compare (call q c.views s (format e).big) q

theorem borrowed_iff :
    Trace (borrowed c e s q) () () () ↔ q.fn ∈ c.functions ∧ q.isArray = c.array ∧
      ∃ out, Compared (call q c.views s (format e).big) q out := by
  rw [borrowed,required,required,compare_iff]

theorem unique {other : Trail IteratorResizeCallback.State}
    (a : Compared (call q vs s big) q out) (d : Compared (call q vs s big) q other) :
    out = other := (calls_iff.mp a).unique (calls_iff.mp d)

def lens (c : Context) : ResizeSequence.Lens (IteratorStable.engine c) where
  code := borrowed c
  inspect := Inspect c
  realizes := inspect_iff
  runs := by
    rintro _ _ _ _ _ _ ⟨_,fn,mode,_,out,ran,_⟩
    exact borrowed_iff.mpr ⟨fn,mode,out,ran⟩

end JsProof.Test262.ResizeStable
