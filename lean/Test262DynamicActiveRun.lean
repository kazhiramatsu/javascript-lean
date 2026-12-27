import Test262DynamicActiveTarget
import Test262DynamicActiveScript

/-!
Host policy for this graph fragment. A literal request must match the supplied file, or be the explicitly refused empty string in the empty case. Nested ToString requests are refused only for the exact computed Promise string. Unsupported resolution never produces a rejection. A successful namespace and host errors inhabit separate object ids. Host errors are represented by opaque per-request identity tokens.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicActive
open Values (Text)

inductive Host where
  | onlyEmpty
  | file (name : String)
  deriving Repr

inductive Answer where
  | namespaceObject
  | unavailable (text : Text)
  deriving Repr

structure Reply where
  id : Nat
  answer : Answer
  deriving Repr

def respond (policy : Host) (r : Request) : Option Answer := do
  guard r.attributes.isEmpty
  match r.argument with
  | .literal _ =>
    match policy with
    | .onlyEmpty =>
      guard r.name.isEmpty
      return .unavailable []
    | .file path =>
      guard (Modules.Parse.ascii r.name = some path)
      return .namespaceObject
  | .promise _ =>
    guard (r.name = Intrinsic.promiseText)
    return .unavailable Intrinsic.promiseText

def prepare (policy : Host) : List Request → Option (List Reply)
  | [] => some []
  | r :: rs => do
    let answer ← respond policy r
    return ⟨r.id,answer⟩ :: (← prepare policy rs)

def Reply.result (m : Reply) : Async.Outcome :=
  match m.answer with
  | .namespaceObject => .fulfilled (.object 0)
  | .unavailable _ => .rejected (.object (m.id+1))

def deliver (t : Tasks) : List Reply → Option Tasks
  | [] => some t
  | m :: ms => do deliver (← t.settle m.id m.result) ms

def ready (e : DynamicSyntax.Expr) := (schedule e {}).2

def resolved : Reply := ⟨0,.namespaceObject⟩
def empty : Reply := ⟨0,.unavailable []⟩
def refused (i : Nat) : Reply := ⟨i,.unavailable Intrinsic.promiseText⟩

def missingExpr (tail : DynamicSyntax.Tail) := DynamicSyntax.Expr.literal [] tail
def layered (name : Text) (x y z : DynamicSyntax.Tail) : DynamicSyntax.Expr :=
  .nested (.nested (.literal name x) y) z

theorem okName {text path} (same : Modules.Parse.ascii text = some path) :
    respond (.file path) ⟨0,.literal text,text,[]⟩ = some .namespaceObject := by
  change (guard (Modules.Parse.ascii text = some path) >>= fun _ =>
    some Answer.namespaceObject) = _
  rw [guard,ite_eq_left same]
  rfl

theorem prepared {text path} (same : Modules.Parse.ascii text = some path)
    (tail : DynamicSyntax.Tail) :
    prepare (.file path) (ready (.literal text tail)).requests = some [resolved] := by
  change prepare (.file path) [⟨0,.literal text,text,[]⟩] = _
  rw [prepare,okName same]
  rfl

theorem prepared_layers {text path} (same : Modules.Parse.ascii text = some path)
    (x y z : DynamicSyntax.Tail) :
    prepare (.file path) (ready (layered text x y z)).requests =
      some [resolved,refused 1,refused 2] := by
  change prepare (.file path) [⟨0,.literal text,text,[]⟩,
    ⟨1,.promise 0,Intrinsic.promiseText,[]⟩,⟨2,.promise 1,Intrinsic.promiseText,[]⟩] = _
  rw [prepare,okName same]
  rfl

theorem prepared_empty (x : DynamicSyntax.Tail) :
    prepare .onlyEmpty (ready (missingExpr x)).requests = some [empty] := rfl

structure Finishes (e : DynamicSyntax.Expr) (messages : List Reply) (t : Tasks) : Prop where
  settled : deliver (ready e).tasks messages = some t
  quiet : t.queue = []
  identities : t.fresh = e.depth

def settledOne (r : Reply) : Tasks := ({} : Tasks).alloc.notify 0 [] r.result

theorem one (text : Text) (tail : DynamicSyntax.Tail) (r : Reply) (id : r.id = 0) :
    Finishes (.literal text tail) [r] (settledOne r) ∧
      (settledOne r).lookup 0 = some (.settled r.result) := by
  obtain ⟨i,answer⟩ := r
  change i = 0 at id
  subst i
  cases answer <;> exact ⟨⟨rfl,rfl,rfl⟩,rfl⟩

end JsProof.Test262.DynamicActive
