import Test262DynamicFunctionHeap

/-! Body evaluation with a separate local parameter environment. Simple
duplicate names in this non-strict body are bound in source order,
including missing actuals. There are no writes to argument slots. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DynamicFunction
open Objects.DynamicFunction
open Values (Datum)

def parameters : Environment → List String → List Item → Environment
  | env,[],_ => env
  | env,p::ps,[] => parameters ((p,missing)::env) ps []
  | env,p::ps,v::vs => parameters ((p,v)::env) ps vs

theorem last_binding (x : String) (a b : Item) :
    (parameters [] [x,x] [a,b]).lookup x = some b := by
  change [(x,b),(x,a)].lookup x = some b
  rw [List.lookup_cons]
  have same : (x == x) = true := by
    change decide (x = x) = true
    exact decide_eq_true rfl
  rw [same]

def getArg : Nat → List Item → Item
  | _,[] => missing
  | 0,x::_ => x
  | n+1,_::xs => getArg n xs

inductive Returned where
  | value (v : Item)
  | global (i : Objects.ObjectId)

def globalId := dynamicId + 1

def bindThis (f : Code) :=
  let (_,h) := (install f).allocate {prototype := some DescriptorScripts.root}
  Objects.ArrayCallback.bindThis (fun _ _ => none) globalId false h .undef

theorem caller_global (f : Code) :
    bindThis f = some (.object globalId,((install f).allocate
      {prototype := some DescriptorScripts.root}).2) := rfl

def returnedValue : Step Trace Scalar Item → Step Trace Scalar Returned
  | (.ok v,t) => (.ok (.value v),t)
  | (.abrupt e,t) => (.abrupt e,t)

def execute (f : Code) (s : Trace) (actuals : List Item) :
    Option (Step Trace Scalar Returned) := do
  let (.object receiver,_) ← bindThis f | none
  match f.body with
  | .implicit => return (.ok (.value missing),s)
  | .constant v => return (.ok (.value (.primitive v)),s)
  | .current => return (.ok (.global receiver),s)
  | .argument i => return (.ok (.value (getArg i actuals)),s)
  | .sum x xs =>
    let env := parameters [] f.formals actuals
    let left ← env.lookup x
    return returnedValue (← combine (fun _ => env) s left (xs.map Atom.name))

def invoke (f : Code) (s : Trace) (args : List Argument) :
    Option (Step Trace Scalar Returned) := do
  match ← visit argument s args with
  | (.abrupt e,t) => return (.abrupt e,t)
  | (.ok actuals,t) => execute f t actuals

def Called (f : Code) (s : Trace) (args : List Argument) (v : Returned) (t : Trace) : Prop :=
  ∃ actuals u, Ordered argument s args (.ok actuals,u) ∧
    execute f u actuals = some (.ok v,t)

theorem invoke_iff {f : Code} {s t args v} :
    invoke f s args = some (.ok v,t) ↔ Called f s args v t := by
  unfold invoke
  constructor
  · intro yes
    obtain ⟨⟨r,u⟩,first,rest⟩ := Objects.Assign.bind_some_iff.mp yes
    cases r with
    | abrupt => cases rest
    | ok => exact ⟨_,u,visit_iff.mp first,rest⟩
  · rintro ⟨_,_,first,rest⟩
    exact Objects.Assign.bind_some_iff.mpr ⟨_,visit_iff.mpr first,rest⟩

end JsProof.Test262.DynamicFunction
