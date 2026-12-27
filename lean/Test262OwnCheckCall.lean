import Test262OwnCheckStore
import Test262OwnCheckRules

/-!
Concrete key-conversion hooks. Missing string methods inherited from the partial
intrinsic image are unsupported. An ordinary successful callback has its original
receiver, formal parameter and precise argument list in the event trace.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.OwnCheck
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
def readAtom (s : State) (formal : Option String) (args : List V) : Atom → Option V
  | .literal v => some v
  | .ref x =>
    if formal = some x then some (args.head?.getD .undef)
    else lookup s x

-- A finite table for exact small integer successors. An unsupported
-- value cannot stand for a failed conversion or a JavaScript exception.
def successor (v : V) : Option V := do
  let n ← (List.range 8).find? fun j => decide (v = num j)
  return num (n+1)

def Effect.apply (s : State) (receiver : ObjectId) (formal : Option String)
    (args : List V) : Effect → Option State
  | .none => some s
  | .increment x => do
    guard (formal != some x)
    let next ← successor (← lookup s x)
    let vars ← ProxyCall.change s.extra.vars x next
    return {s with extra := {s.extra with vars}}
  | .remember k a => do
    guard (k = key "hint")
    assign s receiver k (← readAtom s formal args a)

def call (getter : Bool) (s : State) (id recv : ObjectId) (args : List V) :
    Option (Outcome Context V) := do
  let c ← fn s id
  guard (ordinary s recv).isSome
  let t := emit s (.callback getter id recv args)
  let t ← c.effect.apply t recv c.formal args
  match c.exit with
  | .returns value => return (.normal (← readAtom t c.formal args value),t)
  | .raises =>
    let (err,t) := t.allocate {}
    return (.throwValue (.object err),t)

def get (s : State) (i : ObjectId) (k : Key) : Option (Outcome Context V) := do
  guard (ordinary s i).isSome
  let hit ← search s i k s.nodes.length
  match hit with
  | none =>
    guard (k = .symbol toPrimitive)
    return (.normal .undef,s)
  | some ⟨_,.data v ..⟩ => return (.normal v,s)
  | some ⟨_,.accessor none ..⟩ => return (.normal .undef,s)
  | some ⟨_,.accessor (some getter) ..⟩ => call true s getter i []

def ops : Conversion.Operations Context where
  get := get
  callable s v := match v with | .object i => (fn s i).isSome | _ => false
  call s v receiver args := do
    let .object i := v | none
    let .object recv := receiver | none
    call false s i recv args

def Target.eval (s : State) : Target → Option V
  | .variable x => lookup s x
  | .nullish true => some (.primitive .null)
  | .nullish false => some .undef
  | .objectCtor => some (.object OwnCheck.objectCtor)
  | .objectProto => some (.object OwnCheck.objectProto)
  | .method api => some (.object api.id)

def method (s : State) (v : V) (api : API) : Option Unit := do
  let .object i := v | none
  let some ⟨_,.data (.object found) ..⟩ ← search s i (key api.name) s.nodes.length | none
  guard (found == api.id)

-- Ordinary method references must actually reach the recognized builtin.
-- A borrowed method already has its base fixed by the grammar.
def Query.inputs (s : State) (q : Query) : Option (V × V) := do
  let receiver ← q.receiver.eval s
  match q.site with
  | .direct => method s receiver q.api
  | .borrowed => guard (q.api != .hasOwn)
  | .staticCall => guard (q.api = .hasOwn)
  let input ← readAtom s none [] q.input
  return (receiver,input)

def Query.run (s : State) (q : Query) : Option (Outcome Context V) := do
  let (receiver,input) ← q.inputs s
  Probe.run ops toPrimitive visible q.api receiver input s

def Query.Checked (s : State) (q : Query) (out : Outcome Context V) : Prop :=
  ∃ receiver input, q.inputs s = some (receiver,input) ∧
    Probe.Checked ops toPrimitive visible q.api receiver input s out

theorem Query.run_iff {q : Query} {s : State} {out} :
    q.run s = some out ↔ q.Checked s out := by
  constructor
  · intro ok
    obtain ⟨⟨recv,arg⟩,inputs,result⟩ := unpack ok
    exact ⟨recv,arg,inputs,Probe.run_iff.mp result⟩
  · rintro ⟨recv,arg,inputs,result⟩
    rw [run,inputs]
    exact Probe.run_iff.mpr result
end JsProof.Test262.OwnCheck
