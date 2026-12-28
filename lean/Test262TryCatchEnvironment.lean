import ObjectCompoundEnv
import ObjectPrototypeWalk
import Test262TryFinallyCall
import Test262Assert

/-!
Separate global object bindings, global lexical cells and one dynamic block frame. All arithmetic, property reads and writes in the source fragment use primitive literals and writable data. The initial ordinary heap projects the global object (1), payload (2), errors (3 through 5), prototype links (6 through 8), two possible functions (9 and 10), and the ReferenceError constructor (11). Only allocated identities used by the script may be named.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TryCatch
open JsProof.Objects (Key ObjectId Object Descriptor)
open JsProof.Objects.Compound
open GeneratorMeta (ascii unpack repack)
abbrev V := Objects.Value
abbrev Binding := String × V
abbrev Frame := List Binding

structure State where
  lexical : Frame := []
  inside : Frame := []

abbrev World := Objects.Heap State
abbrev Action := TryFlow.Action World V
abbrev Handler := TryFlow.Handler World V

def key (name : String) := Key.string (ascii name)
def field (name : String) (v : V) := (key name,Descriptor.fresh v)
def global (name : String) (v : V) := (key name,Descriptor.data v true true false)

def realm (globals : List (Key × Descriptor)) (lexical : Frame) (obj : Object) : World :=
  ⟨[{}, {prototype := some 0,properties := globals},obj,
    {prototype := some 6},{prototype := some 7},{prototype := some 8},
    {prototype := some 0},{prototype := some 0},{prototype := some 6},
    {prototype := some 0},{prototype := some 0},
    {prototype := some 0,properties := [(key "prototype",.data (.object 8) false false false)]}],
    ⟨lexical,[]⟩⟩

def calls : Objects.Calls State := fun _ _ _ h => (.typeError,h)

def lookup (x : String) : Frame → Option V
  | [] => none
  | (k,v)::rest => if x = k then some v else lookup x rest

def load (x : String) (s : World) : Nat → Option V
  | 0 => lookup x s.extra.lexical
  | 1 => lookup x s.extra.inside
  | _ => none

def enter (s : World) (cells : Frame) : World :=
  {s with extra := {s.extra with inside := cells}}

def store (x : String) (s : World) : Nat → V → Option (Objects.Outcome State Unit)
  | 0,v => some (.normal (),{s with extra := {s.extra with lexical := (x,v)::s.extra.lexical}})
  | 1,v => some (.normal (),enter s ((x,v)::s.extra.inside))
  | _,_ => none

def context (strict : Bool) (x : String) : Env.Context State :=
  ⟨ascii x,strict,0,calls,load x,store x,fun s => (.object 5,s)⟩

def scopes : List Env.Record := [.frame 1,.frame 0,.object 1 false]

def read (strict : Bool) (x : String) : Action := fun s => do
  let c := context strict x
  let (.normal ptr,t) ← Env.resolve c s scopes | none
  let (result,w) ← Env.read c t ptr
  match result with
  | .normal (_,v) => pure (.normal (some v),w)
  | .throwValue e => pure (.thrown e,w)
  | .typeError => none

def fetch (strict : Bool) (x : String) (s : World) : Option V := do
  let (.normal (some v),_) ← read strict x s | none
  pure v

def write (strict : Bool) (x : String) (v : V) (s : World) : Option World := do
  let c := context strict x
  let (.normal (some ptr),t) ← Env.resolve c s scopes | none
  let (.normal _,w) ← Env.write c t ptr v | none
  pure w

/-- On exit, restore the caller's lexical chain in the state produced by
    the handler. The caller's visible bindings retain any updates. -/
def localBlock (cells : Frame) (body : Action) : Action := fun s => do
  let (r,t) ← body (enter s cells)
  pure (r,enter t s.extra.inside)

def catchAs (name : String) (body : Action) : Handler :=
  fun v => localBlock [(name,v)] body

def assign (strict : Bool) (x : String) (v : V) : Action := fun s => do
  let t ← write strict x v s
  pure (.normal (some v),t)

def property (s : World) (v : V) (name : String) : Option V := do
  let .object i := v | none
  let (.normal a,_) ← Objects.get calls s i (key name) v s.nodes.length | none
  pure a

def referenceCheck (s : World) (v : V) : Option Bool := do
  let .object i := v | none
  let .object target ← property s (.object 11) "prototype" | none
  let o ← s.node i
  Objects.Prototypes.walk s target o.prototype s.nodes.length

end JsProof.Test262.TryCatch
