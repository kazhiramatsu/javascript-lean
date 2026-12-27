import Test262ObjectCreateEval
import ObjectCreateKeys

/-!
Instantiation precedes all evaluation. A throwing right-hand side never
updates the destination. The loop fragment walks a newly created object
whose prototype has no enumerable names. No loop effect changes that
object or its chain.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectCreate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (Brand)
open ObjectLineage (builtin objectParent functionParent mathId jsonId globalId extraPrototype)

def event (a : Input) (out : Response) : Event :=
  let src := (a.source.map Objects.Value.object).getD .undef
  let attrs := match out.1 with
    | .normal (.object id) => ((out.2.node id).map Object.properties).getD []
    | _ => []
  .create a.prototype src out.1 attrs

def started (a : Input) : Option Response :=
  Creation.run hooks a.heap a.prototype a.source

def storeResult (a : Input) (dest : Option String) (out : Response) : Option World := do
  let (.normal (.object id),t) := out | none
  let s := t.extra.record (event a out)
  let u : World := {t with extra := {s with created := id::s.created}}
  match dest with
  | none => return u
  | some x => assign u x (.object id)

def expectedError (rangeExpected : Bool) (out : Response) : Bool :=
  match out with
  | (.typeError,_) => !rangeExpected
  | (.throwValue (.object i),h) =>
    rangeExpected && (h.node i).any (fun o => o.prototype == some (extraPrototype 4))
  | _ => false

-- The loop must not miss an inherited enumerable property. Inspect
-- the full projected chain before using the own-keys traversal.
def quietChain (h : World) : Nat → Option ObjectId → Bool
  | _,none => true
  | 0,some _ => false
  | n+1,some i => match h.node i with
    | none => false
    | some o => (o.ownKeys.all fun k => !Creation.visible o k) && quietChain h n o.prototype

def visits (h : World) (x dest : String) (k : Key) (o : Object) :
    List Key → Option World
  | [] => some h
  | .symbol _::rest => visits h x dest k o rest
  | .string s::rest => do
    let d ← o.own (.string s)
    if !d.enumerable then return ← visits h x dest k o rest
    let u ← assign h x (.primitive (.text s))
    let t ← if k = .string s then assign u dest (flag true) else some u
    visits t x dest k o rest

def declare (h : World) : Command → Option World
  | .declare x _ | .create (some x) _ | .enumerate x .. => do
    guard (h.extra.lookup x).isNone
    return {h with extra := h.extra.put x .undef}
  | _ => some h

def instantiate (h : World) : List Command → Option World
  | [] => some h
  | c::cs => do instantiate (← declare h c) cs

def live (h : World) : Option String → Bool
  | none => true
  | some x => (h.extra.lookup x).isSome

def phase (h : World) : Command → Option World
  | .declare x expr => do
    let (v,t) ← evaluate h expr
    assign t x v
  | .create dest spec => do
    let a ← arguments h spec
    let out ← started a
    storeResult a dest out
  | .throws expected dest spec => do
    guard (live h dest)
    let a ← arguments h spec
    let out ← started a
    guard (expectedError expected out)
    return record (record out.2 (event a out)) (.caught expected)
  | .define b k desc => do
    let id ← address h b
    let (d,t) ← evaluate h desc
    let (.normal result,u) ← Objects.Properties.defineProperty .object hooks t
      t.nodes.length (.object id) k d | none
    guard (decide (result = .object id))
    return u
  | .assign b k expr => do
    let id ← address h b
    guard (decide (k ≠ key "prototype") || callable h id)
    let (v,t) ← evaluate h expr
    let (.normal true,u) ← Objects.set hooks.call t id k v (.object id) t.nodes.length | none
    return u
  | .remove b k => do
    let id ← address h b
    let (.normal true,t) ← Test262.Properties.delete h id k | none
    return t
  | .enumerate x b k dest => do
    let id ← address h b
    guard (h.extra.created.contains id)
    let obj ← h.node id
    guard (decide (x ≠ dest))
    guard (quietChain h h.nodes.length obj.prototype)
    visits h x dest k obj obj.ownKeys
  | .assert expr => do
    let (v,t) ← evaluate h expr
    guard (decide (v = flag true))
    return record t (.seen v)
  | .same x y => do
    let (a,t) ← evaluate h x
    let (b,u) ← evaluate t y
    guard (Test262.Properties.same a b)
    return record u (.same a b)

def step (h : World) (c : Command) : Option World := do
  let t ← phase h c
  guard (!t.extra.invalid)
  return t

def execute (h : World) : List Command → Option World
  | [] => some h
  | c::cs => do execute (← step h c) cs

def Program.run (p : Program) : Option World := do
  let h ← instantiate initial p.commands
  execute h p.commands

def Command.observes : Command → Bool
  | .same .. | .assert _ | .throws .. => true
  | _ => false

def Command.relevant : Command → Bool
  | .create .. | .throws .. => true
  | _ => false

def Program.interesting (p : Program) : Bool :=
  match p.commands with
  | [.create none ⟨true,none⟩] => true
  | _ => p.commands.any Command.observes && p.commands.any Command.relevant

def Program.check (p : Program) : Bool :=
  p.interesting && p.run.isSome
end JsProof.Test262.ObjectCreate
