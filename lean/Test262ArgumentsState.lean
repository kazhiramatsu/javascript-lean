import Test262ArgumentsRead
import Test262DescriptorHelperRules

/-! A function frame carries the object identity and the surviving
parameter map. Parameter writes materialize their new values in the
data descriptor. Other operations synchronize only existing links,
so deleting and recreating an index cannot bring a link back. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.ArgumentScripts
open Objects DescriptorScripts

structure Link where
  name : String
  index : Nat
  deriving Repr, DecidableEq

def Link.key (l : Link) : Key := Assign.indexKey l.index

structure Frame where
  heap : Store
  id : ObjectId
  links : List Link

def aliases : Nat → List String → List V → List Link
  | i, name::names, _::vs => ⟨name,i⟩ :: aliases (i+1) names vs
  | _, _, _ => []

def parameters (h : Store) : List String → List V → Store
  | [],_ => h
  | name::names,vs =>
    parameters (bindName h name (vs.head?.getD .undef)) names vs.tail

def calleeKey : Key := .string (Assignments.ascii "callee")

def calleeDescriptor (strict : Bool) (f : ObjectId) : Descriptor :=
  if strict then .accessor (some f) (some f) false false
  else .data (.object f) true false true

def withMethods (strict : Bool) (o : Object) (f iter : ObjectId) : Object :=
  (o.put calleeKey (calleeDescriptor strict f)).put (.symbol 0) (.data (.object iter) true false true)

-- Each full Script has exactly one call. Supply distinct identities for
-- Array.prototype.values and the function (or %ThrowTypeError%). A
-- descriptor snapshot can inspect these functions but cannot run them.
def installMethods (strict : Bool) (h : Store) (i : ObjectId) : Store :=
  match h.node i with
  | none => h
  | some o =>
    let (f,t) := h.allocate { normalObject with extensible := !strict }
    let (iter,u) := t.allocate normalObject
    let s := u.setNode i (withMethods strict o f iter)
    { s with extra := { s.extra with
      functions := (f,.opaqueFunction) :: (iter,.opaqueFunction) :: s.extra.functions
      arrayValues := some iter } }

def setup (strict : Bool) (p : Program) (vs : List V) (h : Store) (i : ObjectId) : Frame :=
  let base := bindName (installMethods strict h i) "arguments" (.object i)
  let t := p.body.foldl declared (parameters base p.params vs)
  ⟨t,i,if strict then [] else aliases 0 p.params vs⟩

def enter (strict : Bool) (p : Program) : Option Frame := do
  let values ← p.args.mapM scalarValue
  let (.normal (.object i),h) ← actuals fresh values | none
  return setup strict p values h i

def writeThrough (i : ObjectId) (h : Store) (l : Link) : Option Store := do
  let v ← DescriptorScripts.lookup h l.name
  let o ← h.node i
  let .data _ true e c ← o.own l.key | none
  return h.setNode i (o.put l.key (.data v true e c))

def propagate (i : ObjectId) (h : Store) (links : List Link) : Statement → Option Store
  | .assign x _ =>
    match links.find? (fun l => l.name == x) with
    | some l => writeThrough i h l
    | none => some h
  | _ => some h

def sync (o : Object) (h : Store) : List Link → Option (Store × List Link)
  | [] => some (h,[])
  | l::ls => do
    let v ← DescriptorScripts.lookup h l.name
    let next := (Arguments.Binding.mk v true).sync (o.own l.key)
    let (t,rest) ← sync o (bindName h l.name next.value) ls
    return (t,if next.linked then l::rest else rest)

def advance (strict helper : Bool) (m : Frame) (s : Statement) : Option Frame := do
  let a ← step strict helper m.heap s
  let b ← propagate m.id a m.links s
  let o ← b.node m.id
  let (t,links) ← sync o b m.links
  return ⟨t,m.id,links⟩

def execute (strict helper : Bool) (m : Frame) : List Statement → Option Frame
  | [] => some m
  | s::ss => do execute strict helper (← advance strict helper m s) ss

def invoke (strict helper : Bool) (p : Program) : Option Frame := do
  let m ← enter strict p
  execute strict helper m p.body

def accepts (strict helper : Bool) (p : Program) := (invoke strict helper p).isSome

def check (m : Modes) (helper : Bool) (p : Program) : Bool :=
  admissible p && (!m.includes false || accepts false helper p) &&
    (!m.includes true || accepts true helper p)

end JsProof.Test262.ArgumentScripts
