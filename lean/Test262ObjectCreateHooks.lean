import Test262ObjectCreateRealm

/-!
An effect may write locals, allocate nodes and throw. Every path carries
a frame proof, including unsupported callbacks. Those have a separate
invalid flag and throw undefined, never a modelled TypeError or RangeError.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectCreate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (Brand)
open ObjectLineage (builtin objectParent functionParent mathId jsonId globalId extraPrototype)

structure Effect (h : World) where
  out : Response
  frame : Lineage.Kept h out.2

def quiet (h : World) (s : State) (result : Objects.Completion V) : Effect h :=
  ⟨(result,{h with extra := s}),fun _ _ node => node⟩

def fresh (h : World) (s : State) (o : Object) (abrupt : Bool) : Effect h :=
  let i := h.nodes.length
  let t := (h.allocate o).2
  let r : Objects.Completion V := if abrupt then .throwValue (.object i) else .normal (.object i)
  ⟨(r,{t with extra := s}),fun _ _ hit => Heap.allocate_preserves hit o⟩

def closure (h : World) (s : State) (leaf : Leaf) : Effect h :=
  let pair := register h s (.leaf leaf)
  ⟨(.normal pair.1,pair.2),register_kept h s (.leaf leaf)⟩

def postInc (s : State) (x : String) : Option (V × State) := do
  let .primitive (.number n) ← s.lookup x | none
  let old := Objects.Value.primitive (.number n)
  let next ← ObjectBox.plus old (num 1)
  return (old,s.put x next)

def range : Object := {prototype := some (extraPrototype 4)}

def runBody (h : World) (s : State) (receiver : V) (args : List V) :
    Body → Option (Effect h)
  | .leaf .empty => some (quiet h s (.normal .undef))
  | .leaf (.constant v) => some (quiet h s (.normal v))
  | .leaf (.setter dest) => do
    let s ← s.update dest (args.headD .undef)
    return quiet h s (.normal .undef)
  | .factory leaf => some (closure h s leaf)
  | .descriptor entries => some (fresh h s (literalObject entries) false)
  | .observe dest kind => do
    let s ← s.update dest (flag (← kind.test h receiver))
    return fresh h s ordinary false
  | .counter dest threshold => do
    let (old,s) ← postInc s dest
    if threshold.any (fun n => ObjectBox.strict old (num n)) then
      return fresh h s range true
    return fresh h s ordinary false
  | .sum => none

def invoke (id : ObjectId) (receiver : V) (args : List V) (h : World) : Effect h :=
  let s := h.extra.record (.call id receiver args)
  let attempt := (s.callback id).bind (runBody h s receiver args)
  attempt.getD (quiet h {s with invalid := true} (.throwValue .undef))

def hooks : Objects.Properties.Hooks State :=
  ⟨fun id receiver args h => (invoke id receiver args h).out,callable⟩

theorem callback_frame (id : ObjectId) (receiver : V) (args : List V) (h : World) :
    Lineage.Kept h (hooks.call id receiver args h).2 :=
  (invoke id receiver args h).frame

theorem stable : Creation.Stable hooks := fun id receiver h =>
  callback_frame id receiver [] h

theorem created {h : World} {proto source} {result : Response}
    (ok : Creation.run hooks h proto source = some result) :
    Creation.Result h proto result :=
  (Creation.run_iff.mp ok).result stable
end JsProof.Test262.ObjectCreate
