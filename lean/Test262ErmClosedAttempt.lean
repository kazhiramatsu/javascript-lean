import Test262ErmLocalScope

/-!
AsyncDisposableStack closed-state checks. The caller evaluates all arguments before the check.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ErmClosed
open JsProof.Test262.Runtime (Tokens Lexeme)
open JsProof.Objects
open JsProof.Values (Text)
open ResourceStack (Family)
open GeneratorMeta (V key num flag ascii str)
open ResourcePromise (World)
open ResourceEffect (Frame)

open ResourceQueue (Task State promise settle subscribe thenDo)
open ResourceStack (load gate Reads load_iff)
open ResourceEffect (Env resolve)
open ResourcePromise (success)

/-- Two function literals have distinct bodies. No body is entered unless
    the registration succeeds and a later disposal invokes the callback. -/
inductive Op where
  | adopt (n : Nat)
  | defer
  | move
  | use (r : ErmLocal.Resource)
  deriving Repr, Lean.ToExpr

def Op.names : Op → List String
  | .use _ => ["stack","disposable"]
  | .move => ["stack","newStack"]
  | _ => ["stack"]

def Op.setup (op : Op) : List ResourceEffect.Op :=
  ErmLocal.stack .async :: match op with
    | .use r => [r.bind .async "disposable"]
    | _ => []

def Op.method : Op → String
  | .adopt _ => "adopt"
  | .defer => "defer"
  | .move => "move"
  | .use _ => "use"

def Op.args (op : Op) (f : Frame) : Option (Option Resources.Request × World) :=
  match op with
  | .adopt n =>
    let (i,h) := ResourceStack.makeFunction false f.heap
    some (some (.adopt (num n) (.object i)),h)
  | .defer =>
    let (i,h) := ResourceStack.makeFunction false f.heap
    some (some (.defer (.object i)),h)
  | .use _ => do
    let v ← ResourceEffect.lookup f.env f.heap "disposable"
    some (some (.use v),f.heap)
  | .move => some (none,f.heap)

def Fails (env : Env) (i : ObjectId) (h : World) : Option Resources.Request → Prop
  | some r => Resources.register (ResourceEffect.hooks env) .async (.object i) r h =
      some (.error (.builtin .referenceError),h)
  | none => Resources.move .async 4 (.object i) h = (.error .referenceError,h)

/-- Once a stack is closed, none of the four methods invokes an
    argument callback or looks for a dispose hook. The failure preserves
    the entire heap, including argument objects already allocated. -/
theorem denied (env : Env) {i : ObjectId} {h : World}
    (stop : h.extra.stacks i = some (.async,.disposed)) (r : Option Resources.Request) :
    Fails env i h r := by
  have reject := (Resources.closed stop).2.1
  cases r with
  | some _ => exact Resources.denied reject _ _
  | none => rw [Fails]; unfold Resources.move; rw [reject]

def Op.reject (op : Op) (f : Frame) : Option World := do
  guard (f.env.family = .async)
  let i ← resolve f "stack" op.method
  let (_,h) ← op.args f
  guard (h.extra.stacks i = some (.async,.disposed))
  return h

structure Failed (op : Op) (f : Frame) (h : World) : Prop where
  kind : f.env.family = .async
  exactCall : ∃ i j r, Reads .async f.heap f.env.scope "stack" (.object i) ∧
      ResourceEffect.methodId op.method = some j ∧ Reads .async f.heap i op.method (.object j) ∧
      op.args f = some (r,h) ∧ h.extra.stacks i = some (.async,.disposed) ∧ Fails f.env i h r

theorem failed {op : Op} {f h} (ok : op.reject f = some h) : Failed op f h := by
  obtain ⟨_,kind,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨i,name,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨⟨r,t⟩,args,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,shut,eq⟩ := Assign.bind_some_iff.mp rest
  cases eq
  obtain ⟨stack,j,method,read⟩ := ResourceEffect.resolved name
  have k := gate.mp kind
  rw [k] at stack read
  exact ⟨k,i,j,r,stack,method,read,args,gate.mp shut,denied _ (gate.mp shut) _⟩

end JsProof.Test262.ErmClosed
