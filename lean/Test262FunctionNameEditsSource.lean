import Test262FunctionNameEditsRealm

/-! Resolve a method through both Gets or instantiate a fresh named function expression. Empty functions in the descriptor tests also allocate independently. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionNameEdits
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open FunctionStorage (parent infoName)

open FunctionSurface (read call)

def evaluatePath (s : Store) (x : Target) : Option (ObjectId × Store) := do
  let (c,k) ← x.place
  let .object p ← read s c (key "prototype") | none
  let .object i ← read s p (key k) | none
  return (i,s)

def evaluate (s : Store) (x : Target) : Option (ObjectId × Store) := do
  match x with
  | .object => return (7,s)
  | .plain => return FunctionStorage.fresh s (some "f") "" []
  | _ => evaluatePath s x

inductive Loaded (s : Store) : Target → ObjectId → Store → Prop where
  | ctor : Loaded s .object 7 s
  | plain (allocated : FunctionStorage.fresh s (some "f") "" [] = (i,t))
      (unique : s.node i = none)
      (installed : t.node i = some (FunctionStorage.closure (some "f") "" []))
      (others : ∀ j o, s.node j = some o → t.node j = some o) : Loaded s .plain i t
  | method {x : Target} (intrinsic : x.place = some (c,k))
      (proto : Get call s c (key "prototype") (.object c) 4 (.normal (.object p),s))
      (field : Get call s p (key k) (.object p) 4 (.normal (.object i),s)) : Loaded s x i s

theorem loaded_path {s x i t} (ok : evaluatePath s x = some (i,t)) : Loaded s x i t := by
    obtain ⟨⟨c,k⟩,atTarget,r⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨proto,one,r⟩ := Assign.bind_some_iff.mp r
    cases proto with
    | object p =>
      obtain ⟨field,two,r⟩ := Assign.bind_some_iff.mp r
      cases field with
      | object j =>
        cases r
        exact .method atTarget (FunctionSurface.read_get one) (FunctionSurface.read_get two)
      | _ => cases r
    | _ => cases r


theorem loaded {s x i t} (ok : evaluate s x = some (i,t)) : Loaded s x i t := by
  cases x with
  | object => cases ok;exact .ctor
  | plain =>
    cases ok
    obtain ⟨a,b,c⟩ := FunctionStorage.allocated (h:=s) (name:=some "f") (inferred:="") (ps:=[]) rfl
    exact .plain rfl a b c
  | _ => exact loaded_path ok

end JsProof.Test262.FunctionNameEdits
