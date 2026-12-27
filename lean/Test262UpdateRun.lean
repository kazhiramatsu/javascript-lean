import Test262UpdateReference

/-!
Instantiating all var declarations precedes statement evaluation. The
expression value can be consumed immediately by isNaN, a new initializer,
or a comparison. The expected-side sum is independently evaluated.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.Update
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Objects.Update (Operation Direction Position Actions)
open ObjectBox (World State Brand lookup put)


def view (isNaN : Bool) (v : V) : Option V := do
  if !isNaN then return v
  let .primitive d := v | none
  return flag (← Compound.number d).isNaN

def evaluate (h : World) : Subject → Option (V × World)
  | .read t => do
    let v ← load h (← target h t)
    return (v,h)
  | .update op t => do
    let (.normal v,u) ← Objects.Update.run (actions t) op h | none
    return (v,u)

def eval (h : World) (e : Expr) : Option (V × World) := do
  let (v,u) ← evaluate h e.term
  return (← view e.testNaN v,u)

def initializeValue (h : World) : Init → Option (V × World)
  | .data parts v => nest h v parts
  | .empty => some (ObjectBox.literalObject h [])
  | .function v => some (ObjectBox.generated h v)
  | .wrapper b v => wrap h b v
  | .evaluate e => eval h e

def Expected.result : Expected → Option V
  | .direct v => some v
  | .sum minus a b => do
    let op := if minus then Objects.Compound.Binary.sub else .add
    let .normal v ← Compound.compute op (.primitive (.number a)) (.primitive (.number b)) | none
    return v

def prepare (h : World) (c : Command) : World :=
  match c.declares with
  | none => h
  | some x =>
    if (ObjectBox.lookup h x).isSome then h else ObjectBox.put h x .undef

def start (cs : List Command) : World := cs.foldl prepare initial

def step (h : World) : Command → Option World
  | .declare _ => some h
  | .initialize x v => do
    guard (ObjectBox.lookup h x).isSome
    let (v,t) ← initializeValue h v
    return ObjectBox.put t x v
  | .assign ref v => do
    let lhs ← target h ref
    let (.normal (),t) ← save h lhs v | none
    return t
  | .run op ref => do
    let (.normal _,t) ← Objects.Update.run (actions ref) op h | none
    return t
  | .check mode e right => do
    let (v,t) ← eval h e
    let want ← right.result
    guard (mode.test v want)
    return t

def process (h : World) : List Command → Option World
  | [] => some h
  | c::cs => do process (← step h c) cs

def Program.run (p : Program) := process (start p.commands) p.commands
def Program.check (p : Program) :=
  p.commands.any Command.observes && p.commands.any Command.updates && p.run.isSome

theorem duplicate_var {h : World} {c : Command} {x : String} {v : V}
    (decl : c.declares = some x) (already : ObjectBox.lookup h x = some v) :
    prepare h c = h := by
  rw [prepare,decl]; dsimp only
  rw [already]; rfl

theorem prepare_fresh {h : World} {c : Command} {x : String}
    (decl : c.declares = some x) (absent : ObjectBox.lookup h x = none) :
    prepare h c = ObjectBox.put h x .undef := by
  rw [prepare,decl]; dsimp only
  rw [absent]; rfl
end JsProof.Test262.Update
