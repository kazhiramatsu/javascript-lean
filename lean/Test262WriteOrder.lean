import Test262WriteSyntax

set_option backward.match.sparseCases false
namespace JsProof.Test262.Destructuring.Write

/-!
An assignment element resolves its simple reference before advancing.
A nested array or object instead starts its work after the value arrives.
The outer iterator remains open on a failed reference evaluation. A
failed step closes nothing. Subsequent failures close only an open
iterator. These three paths must be distinguished even for rest.
-/

inductive Destination where
  | saved (ref : Reference) (name : String) (init : Option Expr)
  | nested (p : Pattern)

def member (strict : Bool) (base : Expr) (key : Property) : Action Reference := do
  let obj ← expression "" base
  let k ← keyOf key
  pure (.member obj k strict)

def save (strict : Bool) : Pattern → Action Destination
  | .bind x => do return .saved (← resolve strict x) x none
  | .member obj k => do return .saved (← member strict obj k) "" none
  | .fallback (.bind x) init => do return .saved (← resolve strict x) x (some init)
  | .fallback (.member obj k) init => do
    return .saved (← member strict obj k) "" (some init)
  | p => pure (.nested p)

def deliver (recur : BindValue) (value : Value) : Destination → Action Unit
  | .nested p => recur p value
  | .saved r _ none => put value r
  | .saved r name (some init) => do
    let out ← choose (.bind name) init value
    put out r

def saveForStep (strict : Bool) (target : Pattern) (it : Cursor) : Action Destination :=
  ⟨fun s => match (save strict target).run s with
    | none => none
    | some (.ok dest, t) => some (.ok dest,t)
    | some (.error e,t) =>
      match (settle it (.error e)).run t with
      | none => none
      | some (_,u) => some (.error e,u)⟩

def consume (strict : Bool) (recur : BindValue) : List Pattern → Cursor → Action Unit
  | [], current => close current
  | [.rest p], current => do
    let dest ← saveForStep strict p current
    let vs ← restValues current
    let a ← allocate (.array vs)
    deliver recur a dest
  | .hole :: tail, current => do
    let (_,next) ← readItem false current
    consume strict recur tail next
  | p :: tail, current => do
    let dest ← saveForStep strict p current
    let (v,next) ← readItem true current
    protect next (deliver recur v dest) (consume strict recur tail next)

-- String wrappers enumerate UTF-16 code units. The string iterator
-- used for an array pattern instead enumerates code points.
def unitsFrom (skip : List Key) : Nat → Values.Text → Action Fields
  | _, [] => pure []
  | n, u :: us => do
    let k := Key.index n
    if skip.contains k then return ← unitsFrom skip (n+1) us
    log (.copy k)
    let more ← unitsFrom skip (n+1) us
    return (k,.data (.str [u]) true) :: more

def copySource (v : Value) (excluded : List Key) : Action Value :=
  match v with
  | .num _ | .flag _ | .symbol _ => allocate (.object [])
  | .str s => do allocate (.object (← unitsFrom excluded 0 s))
  | _ => copyData v excluded

-- No one-character string name is inherited from the pristine
-- Array or Object prototypes. The array operand can itself be a rest
-- array. Its named own properties in the grammar consist of length.
def sourceRead (input : Value) (k : Key) : Action Value := do
  if let .obj id := input then
    if let .name x := k then
      if let [_] := bytes x then
        if let .array _ ← cellAt id then return .undef
  property input k

def properties (strict : Bool) (recur : BindValue) (input : Value) :
    List Pattern → List Key → Action Unit
  | [], _ => pure ()
  | [.rest p], seen => do
    let dest ← save strict p
    let v ← copySource input seen
    deliver recur v dest
  | .property propertyName target :: tail, seen => do
    let k ← keyOf propertyName
    let dest ← save strict target
    let v ← sourceRead input k
    deliver recur v dest
    properties strict recur input tail (k :: seen)
  | _, _ => unsupported

theorem saved_ok {strict target s dest t}
    (h : (save strict target).run s = some (.ok dest,t)) (it : Cursor) :
    (saveForStep strict target it).run s = some (.ok dest,t) := by
  simp only [saveForStep,h]

theorem failed_reference_closes {strict target s e t it result u}
    (h : (save strict target).run s = some (.error e,t))
    (closed : (close it).run t = some (result,u)) :
    (saveForStep strict target it).run s = some (.error e,u) := by
  simp only [saveForStep,h,prior_error closed e]

theorem rest_before_step {strict target s e t it result u}
    (h : (save strict target).run s = some (.error e,t))
    (closed : (close it).run t = some (result,u)) (recur : BindValue) :
    (consume strict recur [.rest target] it).run s = some (.error e,u) := by
  rw [consume]
  exact abrupt_bind (failed_reference_closes h closed) _

theorem exhausted_rest {strict target s dest t it vs u}
    (h : (save strict target).run s = some (.ok dest,t))
    (done : (restValues it).run t = some (.ok vs,u)) (recur : BindValue) :
    (consume strict recur [.rest target] it).run s =
      (deliver recur (.obj u.nextId) dest).run (u.allocate (.array vs)) := by
  rw [consume,normal_bind (saved_ok h it),normal_bind done]
  rfl

theorem init_saved {s name init v t}
    (ready : (expression name init).run s = some (.ok v,t)) (recur : BindValue) (r : Reference) :
    (deliver recur .undef (.saved r name (some init))).run s = (put v r).run t := by
  rw [deliver,missing_chooses,targetName,normal_bind ready]

theorem saved_failed {s name init e t}
    (bad : (expression name init).run s = some (.error e,t)) (recur : BindValue) (r : Reference) :
    (deliver recur .undef (.saved r name (some init))).run s = some (.error e,t) := by
  rw [deliver,missing_chooses,targetName]
  exact abrupt_bind bad _

end JsProof.Test262.Destructuring.Write
