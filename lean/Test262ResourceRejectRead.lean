import Test262ResourceThrows
import Test262ResourceTurnRead

/-! Both surfaces of the test helper are accepted. A variable captured
from the Script and a function-scoped variable use different stores. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 3500000
namespace JsProof.Test262.ResourceReject
open Objects ResourceStack ResourceBuiltin ResourceBrand ResourceQueue
open GeneratorMeta (V key ascii num flag str)
open ResourcePromise (World)

abbrev Tokens := Runtime.Tokens
abbrev lexAll := ResourceStack.lexAll

structure Program where
  outside : Bool
  body : List ResourceBrand.Op
  deriving Repr, Lean.ToExpr

def parse (ts : Tokens) : Option Program := do
  let (outside,t) ← (do
    let some ((.async,.dispose),t) := ResourceBrand.Parse.init ts | none
    return (true,← ResourceTurn.Parse.wrapper t)) <|> (do
    let some ((.async,.dispose),t) := ResourceBrand.Parse.init (← ResourceTurn.Parse.wrapper ts) | none
    return (false,t))
  let t := t.reverse
  let t ← ProtoRealm.Read.take [.semi,.rp,.rc] t
  let ops ← ResourceBrand.Parse.ops .async .dispose true t.length t.reverse
  guard (ops.any fun op => match op with | .denied _ => true | _ => false)
  return ⟨outside,ops⟩

abbrev Locals := List (String × V)

def find : Locals → String → Option V
  | [],_ => none
  | (x,v) :: xs,y => if x = y then some v else find xs y

theorem recent (x : String) (v : V) (xs : Locals) :
    find ((x,v)::xs) x = some v := ite_eq_left rfl

theorem other {x y : String} (ne : x ≠ y) (v : V) (xs : Locals) :
    find ((x,v)::xs) y = find xs y := ite_eq_right ne

structure Frame where
  machine : Machine
  locals : Locals

def initialLocals (p : Program) : Locals :=
  (p.body.filterMap Op.binding).map fun x => (x,.undef)

def enter (p : Program) : Option Frame := do
  let h := ResourceBuiltin.realm .async
  let locals := initialLocals p
  if p.outside then
    let t ← GlobalVar.introduce 2 h (key "disposeAsync")
    let (v,u) ← ResourceBuiltin.fetch .async .dispose t
    let w ← GlobalVar.place 2 u (key "disposeAsync") v
    return ⟨⟨w,3⟩,locals⟩
  let (v,u) ← ResourceBuiltin.fetch .async .dispose h
  return ⟨⟨u,3⟩,("disposeAsync",v)::locals⟩

theorem locality (p : Program) :
    ∃ f, enter p = some f ∧
      (if p.outside then
        load .async f.machine.heap 2 "disposeAsync" = some (.object 6) ∧
        f.locals = initialLocals p
       else
        load .async f.machine.heap 2 "disposeAsync" = some .undef ∧
        find f.locals "disposeAsync" = some (.object 6)) := by
  obtain ⟨outside,ops⟩ := p
  cases outside <;> exact ⟨_,rfl,rfl,rfl⟩

def locate (f : Frame) : Option V := do
  if let some target := find f.locals "disposeAsync" then return target
  load .async f.machine.heap 2 "disposeAsync"

def bind (f : Frame) (name : String) (v : V) (m : Machine) : Option Frame := do
  guard (find f.locals name).isSome
  return ⟨m,(name,v)::f.locals⟩

def construct (f : Frame) (dest : String) (c : Family) (arg : Bool) : Option Frame := do
  let m := f.machine
  let constructor := if c = .async then 3 else 24
  let proto := if c = .async then 4 else 25
  guard (load .async m.heap 2 c.name = some (.object constructor))
  let h := if arg then (makeFunction false m.heap).2 else m.heap
  guard (load .async h constructor "prototype" = some (.object proto))
  let (i,t) := Resources.create c proto h
  bind f dest (.object i) {m with heap := t}

def receiver (f : Frame) (m : Machine) : Receiver → Option (V × Machine)
  | .ref name => do return (← find f.locals name,m)
  | x => ResourceBrand.input .async m x

def invoke (f : Frame) (x : Receiver) : Option Frame := do
  let m := f.machine
  guard (load .async m.heap 2 "TypeError" = some (.object 20))
  let h := (makeFunction false m.heap).2
  let (outer,s) := promise {world := h}
  guard (locate {f with machine := {m with heap := s.world}} = some (.object 6))
  guard (load .async s.world 6 "call" = some (.object 23))
  let (value,t) ← receiver f {m with heap := s.world} x
  let u ← expectRejection outer t.heap value
  return ⟨{t with heap := u},f.locals⟩

end JsProof.Test262.ResourceReject
