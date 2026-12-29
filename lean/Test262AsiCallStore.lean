import Test262AsiCallSyntax
import Test262BinaryStore

/-!
An immutable formal captures its value, including object identity.
Globals are read from the current heap. An assignment to the parameter's
property uses the common OrdinarySet model. We accept only successful
strict writes, which have exactly the same result in sloppy mode.
The callable fragment cannot observe this, arguments or function source.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.Asi
open Values
open JsProof.Test262.Runtime (Token Lexeme)

namespace Call
open GeneratorMeta (V num key)
open BinaryScript (World)
open JsProof.Objects (ObjectId)

abbrev Env := List (String × V)

structure Function where
  env : Env
  formal : Option String
  store : Option (String × Nat × End)
  result : Option Term

structure Memory where
  heap : World := BinaryScript.initial
  closures : List (ObjectId × Function) := []
  calls : List (ObjectId × Option V) := []

abbrev Result := Option (V × Memory)

def find (x : String) : Env → Option V
  | [] => none
  | (n,v)::t => if x = n then some v else find x t

def read (s : Memory) (env : Env) (x : String) : Option V :=
  (find x env).orElse fun _ => BinaryScript.lookup s.heap x

theorem captured (ok : find x env = some v) (s : Memory) :
    read s env x = some v := by rw [read,ok]; rfl

def put (s : Memory) (x : String) (v : V) : Memory :=
  {s with heap := BinaryScript.put s.heap x v}

theorem put_here (s : Memory) (x : String) (v : V) :
    read (put s x v) [] x = some v := by
  change (((x,v)::s.heap.extra.locals).find? (fun p => p.1 == x)).map Prod.snd = some v
  rw [List.find?_cons]
  dsimp only
  have same : (x == x) = true := decide_eq_true rfl
  rw [same]
  rfl

def lookup (s : Memory) (id : ObjectId) :=
  (s.closures.find? fun a => a.1 == id).map Prod.snd

def bind (name : Option String) (v : V) (env : Env) :=
  match name with
  | some n => (n,v)::env
  | none => env

def allocate (s : Memory) (env : Env) (self formal : Option String)
    (store : Option (String × Nat × End)) (result : Option Term) : V × Memory :=
  let id := s.heap.nodes.length
  let v := JsProof.Objects.Value.object id
  let u := ObjectBox.generated (BinaryScript.project s.heap) .undef
  let code : Function := ⟨bind self v env,formal,store,result⟩
  (v,{s with heap := BinaryScript.restore s.heap u.2, closures := (id,code)::s.closures})

theorem allocate_lookup (s env self formal store result) :
    let id := s.heap.nodes.length
    let (v,t) := allocate s env self formal store result
    v = .object id ∧ lookup t id = some ⟨bind self v env,formal,store,result⟩ := by
  dsimp only [allocate]
  refine ⟨rfl,?_⟩
  unfold lookup
  rw [List.find?_cons]
  dsimp only
  have same : (s.heap.nodes.length == s.heap.nodes.length) = true := Nat.beq_refl _
  rw [same]
  rfl

def settle (s : Memory) (step : BinaryScript.Step) : Result := do
  let some (.ok v,t) := step | none
  return (v,{s with heap := t})

def fresh (s : Memory) : Result := do
  let (v,h) ← BinaryScript.applyObject s.heap .construct .undef
  return (v,{s with heap := h})

def literal (s : Memory) (fields : List (JsProof.Objects.Key × V)) : V × Memory :=
  let (v,h) := BinaryScript.makeObject s.heap fields
  (v,{s with heap := h})

def enter (s : Memory) (env : Env) (store : Option (String × Nat × End)) :
    Option Memory := do
  let some (x,n,_) := store | return s
  let .object i ← read s env x | none
  let (_,t) ← settle s (BinaryScript.writeField true i "x" (num n) s.heap)
  return t

theorem assigned {s : Memory} {env x i n stop u}
    (base : read s env x = some (.object i))
    (ok : BinaryScript.dataSet s.heap i (key "x") (num n) = some (.normal true,u)) :
    enter s env (some (x,n,stop)) = some {s with heap := u} ∧
    ∀ strict, BinaryScript.writeField strict i "x" (num n) s.heap = some (.ok (num n),u) := by
  have write : ∀ strict, BinaryScript.writeField strict i "x" (num n) s.heap =
      some (.ok (num n),u) := by
    intro strict
    rw [BinaryScript.writeField,ok]
    cases strict <;> rfl
  refine ⟨?_,write⟩
  simp only [enter,base,Option.bind_eq_bind,Option.bind,write]
  rfl

end Call

end JsProof.Test262.Asi
