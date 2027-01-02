import FlowResizeStableTyped

/-! Dispatch follows the typed-array prototype chain. Validation of a
view outside the current bounds fails before entering the callback
loop, even if the corresponding borrowed method accepts length zero. -/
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
open Flow.Callback
open Objects.TypedArrays (Witness)
open TypedRABStable (supported)
variable {a : TypedRABStable.Query}
open TypedArrayFamily (projection address)
open TypedCallback (entry name)
open TypedArrayStates (Layout target)

def MethodAt (e : Element) (m : Method) :=
  let h := projection e .prototype (.named (name m))
  let k := TypedArrayProperties.propertyKey (.named (name m))
  ∀ fn : Objects.Calls Unit, Trace (Flow.OrdinaryAccess.get (TypedIntrinsic.dispatch fn)
    (address .prototype e) k target 2) h (.normal (.object (entry m).id)) h

theorem method_iff {l : Layout} :
    MethodAt l.kind m ↔ TypedCallback.Inherited l m :=
  forall_congr' fun fn => by
    rw [Trace,Flow.VM.execution_iff,Flow.OrdinaryAccess.get_iff (TypedIntrinsic.dispatches fn),
      Objects.get_iff]

def Branch (a : TypedRABStable.Query) (vs : Views) (s : Buffer) (e : Element)
    (le : Bool) (b : Block) :=
  let r := a.view vs
  (a.raises = true ∧ s.size < r.endPos ∧ Trace (validate (r.record e b)) () .typeError ()) ∨
  (a.raises = false ∧ ∃ n out, Pulled a vs s e le b n out)

theorem branch_iff :
    Branch a vs s e le b ↔ TypedRABStable.Observed a vs s e le b := by
  constructor
  · rintro (⟨yes,bad,failed⟩|⟨no,n,out,done⟩)
    · exact .rejected yes bad (validate_iff.mp failed)
    · exact .returned no (pulled_iff.mp done)
  · intro ok
    cases ok with
    | rejected y bad failed => exact .inl ⟨y,bad,validate_iff.mpr failed⟩
    | returned no done => exact .inr ⟨no,_,_,pulled_iff.mpr done⟩

def Direct (c : Context) (e : Element) (le : Bool) (s : Buffer)
    (b : Block) (a : TypedRABStable.Query) :=
  Image e le s b ∧ a.call.fn ∈ c.functions ∧ a.call.isArray = c.array ∧
    supported a.call.method = true ∧ MethodAt e a.call.method ∧ Branch a c.views s e le b

theorem direct_iff : Direct c e le s b a ↔ TypedRABStable.Inspected c e le s b a := by
  let r := a.view c.views
  have route := method_iff (l:=⟨e,r.offset*e.bytes,r.count⟩) (m:=a.call.method)
  exact ⟨fun ⟨im,decl,mode,ok,get,run⟩ => ⟨im,decl,mode,ok,route.mp get,branch_iff.mp run⟩,
    fun h => ⟨h.image,h.declared,h.mode,h.method,route.mpr h.inherited,branch_iff.mpr h.execution⟩⟩

end JsProof.Test262.ResizeStable
