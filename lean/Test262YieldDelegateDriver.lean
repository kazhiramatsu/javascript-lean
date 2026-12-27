import Test262YieldDelegateRequest
import Test262YieldDelegateProgram
import Test262PropertyHelper

/-!
Script declaration instantiation, setup operations, requests and explicit postconditions. A read witnessing a successful assertion threads the post-read state into the next read. TypeError is checked by constructor identity or the abrupt category, never by message text.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.YieldDelegate
open Values Objects

def Command.variables : Command → List String
  | .reserve xs => xs
  | .set true x _ => [x]
  | _ => []

def Command.generator : Command → Option Generator
  | .define g => some g
  | _ => none

def Program.initial (p : Program) : Option Memory := do
  let [g] := p.commands.filterMap Command.generator | none
  let xs := p.commands.flatMap Command.variables
  guard (Read.distinct (g.name :: xs))
  return {generator := g,vars := xs.map fun x => (x,.undef)}

def Initial.eval (h : Memory) : Initial → Option (V × Memory)
  | .atom a => do return (← a.eval {} h,h)
  | .testError =>
    let (i,t) := h.alloc .testError
    some (.object i,t)
  | .literal ms => do
    let (i,t) ← h.literal ms
    return (.object i,t)
  | .collection items => do
    let (xs,t) ← h.collect items
    let (i,t) := t.alloc (.collection xs) (Arrays.build (some 0) xs.length (xs.map some))
    return (.object i,t)
  | .install ms k code => do
    let (i,t) ← h.literal ms
    return (.object i,← t.getter i k code)
  | .start name => do
    guard (name == h.generator.name)
    let (i,t) := h.alloc (.generator .start)
    return (.object i,t)
  | .request _ => none

def Command.ordinary (h : Memory) : Command → Option Memory
  | .reserve _ | .define _ => some h
  | .set _ x init => do
    let (v,t) ← init.eval h
    t.set x v
  | .getter name k code => do h.getter (← h.reference name) k code
  | .factory name code => do h.factory (← h.reference name) code
  | .update name b => do h.update (← h.reference name) b
  | _ => none

def Memory.kind (h : Memory) : V → Option String
  | .primitive .undef => some "undefined"
  | .primitive .null => some "object"
  | .primitive (.flag _) => some "boolean"
  | .primitive (.number _) => some "number"
  | .primitive (.big _) => some "bigint"
  | .primitive (.text _) => some "string"
  | .symbol _ => some "symbol"
  | .object i => do return if (← h.role i).callable then "function" else "object"

def Memory.errorConstructor (h : Memory) (i : ObjectId) : Option V := do
  match ← h.role i with
  | .failure (.typeError _) => return .object 1
  | .failure .referenceError => return .object 2
  | _ => none

def Memory.argument (h : Memory) (i : ObjectId) (k : Key) : Option V := do
  let .args ← h.role i | none
  let o ← h.heap.node i
  match o.own k with
  | none => return .undef
  | some (.data v ..) => return v
  | _ => none

def Term.eval (h : Memory) : Term → Option (V × Memory)
  | .atom a => do return (← a.eval {} h,h)
  | .kind x => do return (.primitive (.text (units (← h.kind (← h.lookup x)))),h)
  | .field x k => do
    let (.ok v,t) ← h.read (← h.reference x) k | none
    return (v,t)
  | .constructorOf x => do return (← h.errorConstructor (← h.reference x),h)
  | .typeError => some (.object 1,h)
  | .referenceError => some (.object 2,h)
  | .length x => do return (← h.argument (← h.reference x) Assign.lengthKey,h)
  | .atIndex x n => do return (← h.argument (← h.reference x) (Assign.indexKey n),h)

inductive Driver where
  | ignore | save (name : String) | checkThrow
  deriving Repr

inductive Instruction where
  | basic (c : Command)
  | ask (d : Driver) (req : Next)
  | compare (left right : Term)
  deriving Repr

def Command.instruction : Command → Instruction
  | .set _ x (.request n) => .ask (.save x) n
  | .request n => .ask .ignore n
  | .throws n => .ask .checkThrow n
  | .same a b => .compare a b
  | c => .basic c

inductive Entry where
  | request (d : Driver) (obs : Observation)
  | same (l r : V)
  deriving Repr

def Driver.accept (h : Memory) : Driver → Response → Option Memory
  | .ignore,.ok _ => some h
  | .save x,.ok v => h.set x v
  | .checkThrow,.error (.typeError _) => some h
  | _,_ => none

abbrev Action := List Entry × Memory

def perform (h : Memory) : Instruction → Option Action
  | .basic c => do return ([],← c.ordinary h)
  | .ask d req => do
    let (obs,t) ← req.invoke h
    return ([.request d obs],← d.accept t obs.outcome)
  | .compare a b => do
    let (x,t) ← a.eval h
    let (y,r) ← b.eval t
    guard (Test262.Properties.same x y)
    return ([.same x y],r)

def run : Memory → List Command → Option Action
  | h,[] => some ([],h)
  | h,c :: cs => do
    let (xs,t) ← perform h c.instruction
    let (ys,r) ← run t cs
    return (xs ++ ys,r)

def Entry.requested : Entry → Bool
  | .request .. => true
  | _ => false

def Entry.asserted : Entry → Bool
  | .same .. | .request .checkThrow _ => true
  | _ => false

def observed (events : List Entry) := events.any Entry.requested && events.any Entry.asserted

def Program.execute (p : Program) : Option Action := do
  let h ← p.initial
  let r ← run h p.commands
  guard (observed r.1)
  return r

def Program.check (p : Program) : Bool := p.execute.isSome
end JsProof.Test262.YieldDelegate
