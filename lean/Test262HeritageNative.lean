import Test262HeritageGraph

/-!
Native construction projected to the observations of this profile.
Retain allocation identities, the kind of successful construction,
and the prototype selected through newTarget. Operations on the fresh
intrinsic's internal data are outside the profile.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Heritage
open Values Objects Classes

inductive Input where
  | absent | undef | natural (n : Nat) | text (value : Text)
  | array (id : ObjectId) | object (id : ObjectId)
  | buffer (id : ObjectId) (size : Nat)
  | executor (id : ObjectId) (arrow : Bool)
  deriving Repr, DecidableEq

inductive Birth where
  | object | array (length : Nat)
  | buffer (shared : Bool) (bytes : Nat)
  | view (source : ObjectId) (bytes : Nat)
  | typed (kind : Typed) (length bytes : Nat)
  | boxed (value : Datum)
  | emptyFunction | epoch | emptyPattern
  | pending (executor : ObjectId)
  | weak (target : ObjectId)
  | error (kind : ErrorKind) (message : Option Text)
  | aggregate (input : ObjectId)
  | emptyMap (weak : Bool) | emptySet (weak : Bool)
  deriving Repr, DecidableEq

/-- Refusal is distinct from a thrown TypeError. The Promise executor
    is an empty function. It completes synchronously and queues no job.
    Empty Function construction assumes HostEnsureCanCompileStrings
    succeeds for a source with empty parameters and body. -/
def describe : Builtin → Input → Option (Except Failure Birth)
  | .symbol,_ | .bigint,_ => some (.error .typeError)
  | .object,_ => some (.ok .object)
  | .array,.absent => some (.ok (.array 0))
  | .array,.natural n => some (.ok (.array n))
  | .array,.undef | .array,.text _ => some (.ok (.array 1))
  | .buffer shared,.absent | .buffer shared,.undef => some (.ok (.buffer shared 0))
  | .buffer shared,.natural n => some (.ok (.buffer shared n))
  | .view,.buffer id n => some (.ok (.view id n))
  | .typed k,.absent | .typed k,.undef => some (.ok (.typed k 0 0))
  | .typed k,.natural n => some (.ok (.typed k n (k.bytes*n)))
  | .bool,.absent | .bool,.undef => some (.ok (.boxed (.flag false)))
  | .bool,.natural n => some (.ok (.boxed (.flag (n != 0))))
  | .number,.absent => some (.ok (.boxed (.number .posZero)))
  | .number,.natural n => some (.ok (.boxed (.number (.ofNat n))))
  | .string,.absent => some (.ok (.boxed (.text [])))
  | .string,.text s => some (.ok (.boxed (.text s)))
  | .function,.absent => some (.ok .emptyFunction)
  | .date,.natural 0 => some (.ok .epoch)
  | .regexp,.absent => some (.ok .emptyPattern)
  | .promise,.executor id _ => some (.ok (.pending id))
  | .weakRef,.object id => some (.ok (.weak id))
  | .error k,.absent | .error k,.undef => some (.ok (.error k none))
  | .error k,.text s => some (.ok (.error k (some s)))
  | .aggregate,.array id => some (.ok (.aggregate id))
  | .map weak,.absent | .map weak,.undef => some (.ok (.emptyMap weak))
  | .set weak,.absent | .set weak,.undef => some (.ok (.emptySet weak))
  | _,_ => none

structure World where
  baseName : String
  base : Builtin
  root : Installed
  heap : Store
  bodies : List (String × Body) := []
  buffers : List (String × (ObjectId × Nat)) := []
  births : List (ObjectId × Birth) := []
  deriving Repr

def initial (p : Program) : Option World := do
  guard (builtin p.parent = some p.builtin)
  let (l,h) ← links Classes.empty none
  let cls : Installed := ⟨l.ctor,l.proto,[]⟩
  let ready := {h with extra := {h.extra with classes := [(p.parent,cls)]}}
  return {baseName := p.parent,base := p.builtin,root := cls,heap := ready}

def World.fresh (w : World) (name : String) : Bool :=
  (Classes.lookup name w.heap.extra.classes).isNone &&
  (Classes.lookup name w.heap.extra.locals).isNone && (Classes.lookup name w.buffers).isNone

def World.install (w : World) (d : Declaration) : Option World := do
  guard (w.baseName = d.parent ∧ w.fresh d.name = true)
  let (.normal (),heap) ← Classes.declare (applyCode 1) w.heap d.classDecl | none
  return {w with heap, bodies := (d.name,d.body) :: w.bodies}

def World.buffer (w : World) (name : String) (n : Nat) : Option World := do
  guard (w.fresh name && n ≤ 1024)
  let (id,h) := w.heap.allocate {}
  return {w with heap := h, buffers := (name,id,n) :: w.buffers}

private def freshArg (w : World) (make : ObjectId → Input) : Input × World :=
  let (id,h) := w.heap.allocate {}
  (make id,{w with heap := h})

def evalArg (w : World) : Arg → Option (Input × World)
  | .absent => some (.absent,w)
  | .natural n => if n ≤ 1024 then some (.natural n,w) else none
  | .text s => some (.text s,w)
  | .emptyArray => some (freshArg w .array)
  | .emptyObject => some (freshArg w .object)
  | .freshBuffer n =>
    if n ≤ 1024 then some (freshArg w (fun id => .buffer id n)) else none
  | .buffer name => do
    let (id,n) ← Classes.lookup name w.buffers
    return (.buffer id n,w)
  | .executor arrow => some (freshArg w (fun id => .executor id arrow))

inductive Fault where
  | unsupported
  | thrown (error : Failure)
  deriving Repr, DecidableEq

abbrev ResultOf (α : Type) := Except Fault α × World

def native (w : World) (fn : ObjectId) (args : Input) (target : ObjectId) :
    ResultOf ObjectId :=
  if fn = w.root.ctor ∧ target ≠ fn then
    match describe w.base args with
    | none => (.error .unsupported,w)
    | some (.error e) => (.error (.thrown e),w)
    | some (.ok birth) =>
      match allocateAs w.heap target with
      | none => (.error .unsupported,w)
      | some (id,next) => (.ok id,{w with heap := next,births := (id,birth) :: w.births})
  else (.error .unsupported,w)

theorem native_allocation {w fn args target id final}
    (ok : native w fn args target = (.ok id,final)) :
    fn = w.root.ctor ∧ target ≠ fn ∧
      ∃ birth, describe w.base args = some (.ok birth) ∧
        allocateAs w.heap target = some (id,final.heap) ∧
        final.births = (id,birth) :: w.births := by
  unfold native at ok
  split at ok
  · rename_i ctor
    split at ok
    · cases ok
    · cases ok
    · rename_i birth created
      split at ok
      · cases ok
      · rename_i fresh next allocated
        cases ok
        exact ⟨ctor.1,ctor.2,birth,created,allocated,rfl⟩
  · cases ok

theorem native_fresh {w fn args target id final}
    (ok : native w fn args target = (.ok id,final)) :
    w.heap.node id = none ∧
      ∃ prototype, fromConstructor w.heap target = some prototype ∧ Reach final.heap id prototype := by
  obtain ⟨_,_,_,_,made,_⟩ := native_allocation ok
  obtain ⟨p,read,fresh,_,edge,_⟩ := allocation made
  exact ⟨fresh,p,read,edge⟩

theorem native_preserves_heritage {w fn args target id final proto base o}
    (ok : native w fn args target = (.ok id,final))
    (read : fromConstructor w.heap target = some proto)
    (node : w.heap.node proto = some o) (parent : o.prototype = some base) :
    Reach final.heap id proto ∧ Reach final.heap id base := by
  obtain ⟨_,_,_,_,made,_⟩ := native_allocation ok
  exact derived_edges made read node parent

end JsProof.Test262.Heritage
