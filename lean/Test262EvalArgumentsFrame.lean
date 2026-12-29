import Test262EvalArgumentsRead

/-!
The declarations bind all names except the intentionally unresolvable argument. The fresh caller has just one writable local x or no such binding. A successful assignment reaches that local before the outer global. Only a fully decoded direct numeric assignment to x is implemented. Other nested operations fail closed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.EvalArguments
open Values (Text Datum Number)
open Objects (ObjectId Heap)
open Objects.CallSequence (Argument Action single collect Collected)
open GeneratorMeta (V unpack repack ascii num)
open EvalResult (Engine Completion Site perform Performs perform_iff)

structure Frame where
  globalX : Option V := none
  localX : Option V := none
  unresolved : Option V := none
  calls : Nat := 0
  reads : Nat := 0

abbrev Store := Heap Frame
def start (strict : Bool) (env : Frame) : Store :=
  ⟨(RelationOrder.initial (!strict)).nodes,env⟩

def scopedX (outer inner : Text) : Frame :=
  {globalX := some (text outer),localX := some (text inner)}

def update (h : Store) (v : V) : Option Store :=
  match h.extra.localX,h.extra.globalX with
  | some _,_ => some {h with extra := {h.extra with localX := some v}}
  | none,some _ => some {h with extra := {h.extra with globalX := some v}}
  | none,none => none

def evaluate (direct _strict : Bool) (code : EvalResult.Code) (h : Store) :
    Option (EvalResult.Completion × Store) := do
  guard direct
  let .store .varX n := code | none
  pure (.normal (num n),← update h (num n))

def engine : Engine EvalResult.Code Store := ⟨EvalResult.Inner.decode,evaluate⟩

def forgotten : Action Frame V := fun h =>
  match h.extra.unresolved with
  | some w => some (.normal w,h)
  | none =>
    let (id,t) := h.allocate {prototype := some 17}
    some (.throwValue (.object id),t)

def argument (s : Text) : Argument Frame := single fun h => some (.normal (text s),h)

def stepped (h : Store) (xs : List Text) : Store :=
  {h with extra := {h.extra with calls := h.extra.calls + xs.length + 1,reads := h.extra.reads + xs.length}}

def spread (xs : List Text) : Argument Frame := fun h => do
  let r ← Spread.expand cursorOps ⟨xs,h.extra.calls,h.extra.reads⟩ (xs.length+1)
  let .exhausted := r.exit | none
  pure (.normal r.items,{h with extra := {h.extra with calls := r.state.calls,reads := r.state.reads}})

theorem spreadRuns (h : Store) (xs : List Text) :
    spread xs h = some (.normal (xs.map text),stepped h xs) :=
  repack (full xs h.extra.calls h.extra.reads) rfl

def Inputs.args : Inputs → List (Argument Frame)
  | .leading x => [spread [],argument x]
  | .trailing x => [argument x,spread []]
  | .pair x y => [spread [x,y]]

def Inputs.first : Inputs → Text
  | .leading x | .trailing x | .pair x _ => x

def Inputs.more : Inputs → List Text
  | .leading _ | .trailing _ => []
  | .pair _ y => [y]

def Inputs.stream : Inputs → List Text
  | .leading _ | .trailing _ => []
  | .pair x y => [x,y]

theorem argumentOrder (h : Store) (a : Inputs) :
    Collected h [] a.args (.normal (text a.first :: a.more.map text),stepped h a.stream) := by
  cases a with
  | leading x => exact .next (spreadRuns h []) (.next (vs:=[text x]) rfl .done)
  | trailing x => exact .next (vs:=[text x]) rfl (.next (spreadRuns h []) .done)
  | pair x y => exact .next (spreadRuns h [x,y]) .done

def Program.env : Program → Frame
  | .first .. => {globalX := some .undef}
  | .scope _ before inner _ _ _ => scopedX before inner
  | _ => {}

def Program.args : Program → List (Argument Frame)
  | .first x y _ => [argument x,argument y]
  | .abrupt => [single forgotten]
  | .empty => []
  | .exhausted _ => [spread []]
  | .scope inputs .. => inputs.args

def invoke (strict : Bool) (p : Program) :=
  beginEval engine true strict (start strict p.env) p.args

end JsProof.Test262.EvalArguments
