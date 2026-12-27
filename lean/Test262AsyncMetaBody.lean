import Test262AsyncMetaRealm

/-!
Code generation authority and descriptor helpers are independent
policy dimensions. The reader admits only the two generator creations,
an empty async-generator expression call and metadata observations.
No async request is interpreted by the synchronous generator engine.
The final loop uses an immutable dense array of already evaluated values.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncMeta
open Objects
open GeneratorMeta (Helpers World Command Term Probe Role V)

structure Policy where
  property : Bool
  dynamic : Bool
  deriving Repr, DecidableEq, Lean.ToExpr

def Policy.helpers (p : Policy) : Helpers :=
  if p.property then .property else .plain

def compiles : Term → Bool
  | .construct .. => true
  | .call (.generator ..) _ => false
  | .call .. => true
  | .inspect _ a | .field a _ | .has _ a _ => compiles a
  | .instanceOf a b | .different a b => compiles a || compiles b
  | _ => false

def dynamic : Command → Bool
  | .declare _ e | .truth e | .verify e .. => compiles e
  | .same a b => compiles a || compiles b
  | _ => false

def usesProbe : Command → Bool
  | .verify .. => true
  | _ => false

inductive Statement where
  | ordinary (cmd : Command)
  | verifyBinding (owner expected : String) (prop : Key) (w e c : Bool)
  deriving Repr, Lean.ToExpr

def Statement.hoisted : Statement → Bool
  | .ordinary (.define ..) => true
  | _ => false

/-- The probe supports primitive expectations directly. When value is
    a local object reference the helper also performs an identity check
    before it writes or deletes anything. Its operands are bindings only. -/
def Statement.commands : Statement → List Command
  | .ordinary c => [c]
  | .verifyBinding obj other k w e c =>
    [.same (.field (.binding obj) k) (.binding other),
      .verify (.binding obj) k (.descriptor none w e c)]

inductive Input where
  | freshObject
  | freshSymbol
  | plain (v : Values.Datum)
  deriving Repr, Lean.ToExpr

def Input.allocate (h : World) : Input → V × World
  | .freshObject =>
    let (i,t) := h.fresh .plain {prototype := some GeneratorMeta.objectProto}
    (.object i,t)
  | .freshSymbol => (.symbol h.symbol,{h with symbol := h.symbol+1})
  | .plain v => (.primitive v,h)

def inputs (h : World) : List Input → List V × World
  | [] => ([],h)
  | x :: xs =>
    let (v,t) := x.allocate h
    let (us,u) := inputs t xs
    (v :: us,u)

def callSelf (f supplied : V) : Option V :=
  if f = .object identityMethod then some supplied else none

def compareAll (f : V) : List V → Bool
  | [] => true
  | v :: vs =>
    match callSelf f v with
    | none => false
    | some actual => Properties.same actual v && compareAll f vs

def loopBinding := "getAsyncIterator"

def loopCheck (h : World) : Option (List Input) → Bool
  | none => true
  | some xs =>
    match h.read loopBinding with
    | none => false
    | some f => !xs.isEmpty && compareAll f (inputs h xs).1

structure Program where
  body : List Statement
  loop : Option (List Input) := none
  deriving Repr, Lean.ToExpr

def Program.commands (p : Program) :=
  (p.body.filter Statement.hoisted ++ p.body.filter (fun s => !s.hoisted)).flatMap Statement.commands

def Program.policy (p : Program) : Policy :=
  ⟨p.commands.any usesProbe,p.commands.any dynamic⟩

def Program.observes (p : Program) :=
  p.commands.any Command.observes || p.loop.isSome

def Program.run (p : Program) := GeneratorMeta.execute (initial p.policy.helpers) p.commands

def Program.check (p : Program) (policy : Policy) : Bool :=
  decide (p.policy = policy) && p.observes &&
    match p.run with
    | some (_,t) => loopCheck t p.loop
    | none => false

end JsProof.Test262.AsyncMeta
