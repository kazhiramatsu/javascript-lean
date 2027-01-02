import FlowTypedHasDispatch

/-! The sole supported handler method is read at the actual handler.
Its body allocates a fresh error, captures the receiver and all
arguments, and throws with the updated invocation list. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedHasComposition
open TypedHas
open TypedArrayIndex (Snapshot Classified)
open Objects (Heap Key ObjectId)
open Objects.TypedArrays (Element)
open TypedArrayFamily (Factory)
open GeneratorMeta (key flag V)
open Flow.Linear (Code effect machine fetch)
open DataViewFlow (Trace)
variable {a : Snapshot} {p : TypedHas.Program} {h t : H}
  {e : Element} {f : Factory}
open Flow.Linear (require require_eq)
open Flow.ProxyPresence (Models Methods)
open TypedIntrinsic (read dispatches dispatch)

def lookup (i : ObjectId) : Code H (Objects.Completion (Option ObjectId)) :=
  (read (fun _ _ _ s => (.typeError,s)) i (key "has") 1).bind fun
    | .normal (.object fn) => require (fn = 6) <| .done (.normal (some fn))
    | _ => .blocked "unexpected handler method"

theorem lookup_eq (i : ObjectId) (h : H) : effect (lookup i) h = method h i := by
  rw [lookup,Flow.Linear.sequence,TypedIntrinsic.read,
    Flow.Linear.effect_of_implements (Flow.OrdinaryAccess.get_iff (dispatches _) _ _ _ _),
    method]
  cases Objects.get (fun _ _ _ t => (.typeError,t)) h i (key "has") (.object i) 1 with
  | none => rfl
  | some pair =>
    obtain ⟨exit,t⟩ := pair
    cases exit with
    | normal v =>
      cases v with
      | object fn =>
        dsimp only [Bind.bind,Option.bind]
        rw [require_eq]
        rfl
      | _ => rfl
    | _ => rfl

def call (fn : ObjectId) (self : V) (vs : List V) :
    Code H (Objects.Completion Objects.Value) :=
  require (fn = 6) <| .read fun s =>
    let (i,t) := s.allocate {}
    .write t <| .read fun u =>
      .write {u with extra:=⟨fn,self,vs⟩::s.extra} (.done (.throwValue (.object i)))

theorem call_eq (fn : ObjectId) (self : V) (vs : List V) (h : H) :
    effect (call fn self vs) h = hooks.call h fn self vs := by
  rw [call,require_eq]
  rfl

def actions : Methods (List Invocation) Empty Empty := ⟨lookup,call⟩

theorem models : Models machine actions hooks := by
  constructor
  · intro i s out u
    rw [Flow.Linear.runs_iff,actions,lookup_eq]
    rfl
  · intro fn self vs s out u
    rw [Flow.Linear.runs_iff,actions,call_eq]

end JsProof.Test262.TypedHasComposition
