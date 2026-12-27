import Test262LiteralRead

/-! Array prototype setup and observations. A non-writable inherited
element on Array.prototype can fill a hole but cannot intercept creation
of a literal's own data property. Numeric writes to Array.prototype
also update the prototype array's own length. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.LiteralScripts
open Objects Values

def factory : Arrays.Factory ArrayScripts.State where
  prototype := some ArrayScripts.arrayProto
  brand i s := {s with arrays := i :: s.arrays}

def install (o : Object) (k : Key) (v : V) : Option Object := do
  guard (k.arrayIndex.isSome && (o.own k).isNone)
  let (n,w) ← Arrays.lengthOf o
  let (ok,next) := Arrays.writeElement o n w k v
  if ok then return next.put k (.data v false false true)
  else none

def prototype (h : Realm) (k : Key) (v : V) : Option Realm := do
  let o ← h.node ArrayScripts.arrayProto
  let next ← install o k v
  return h.setNode ArrayScripts.arrayProto next

def Base.eval (h : Realm) : Base → Option V
  | .localRef id => ArrayScripts.lookup h id
  | .prototype => some (.object ArrayScripts.arrayProto)

-- Only arrays can serve as intermediate receivers in an index path.
-- Endpoints can also be primitive values or the intrinsic toString.
def follow (h : Realm) (v : V) : List Key → Option (V × Realm)
  | [] => some (v,h)
  | k :: tail => do
    let .object id := v | none
    guard (ArrayScripts.isArray h id)
    let (next,after) ← ArrayScripts.read h id k
    follow after next tail

private def localBase (name : String) : ArrayScripts.Base := .atom (.localRef name)

def Expression.eval (h : Realm) : Expression → Option (V × Realm)
  | .constant d => some (.primitive d,h)
  | .path b ks => (b.eval h).bind fun x => follow h x ks
  | .typeOf id => (ArrayScripts.Expr.typeof (localBase id)).eval h
  | .instanceOf id => (ArrayScripts.Expr.instance (localBase id)).eval h
  | .owns id key => do
    let .object i ← ArrayScripts.lookup h id | none
    guard (ArrayScripts.isArray h i)
    let o ← h.node i
    return (.primitive (.flag (o.own key).isSome),h)

def compare (h : Realm) (x y : Expression) (condition : V → V → Bool) : Option Realm :=
  (x.eval h).bind fun (a,t) =>
    (y.eval t).bind fun (b,u) => if condition a b then some u else none

def step (h : Realm) : Statement → Option Realm
  | .prototype k d => prototype h k (.primitive d)
  | .declare name entries =>
    (factory.create h entries).map fun (i,t) => ArrayScripts.declare t name (.object i)
  | .bind name e => (e.eval h).map fun (v,t) => ArrayScripts.declare t name v
  | .same neg x y => compare h x y (ArrayScripts.same neg)
  | .branch x y _ => compare h x y ArrayScripts.strict

def execute (h : Realm) : List Statement → Option Realm
  | [] => some h
  | s :: tail => (step h s).bind fun t => execute t tail

def creates : Statement → Bool
  | .declare .. => true
  | _ => false

def asserts : Statement → Bool
  | .same .. | .branch .. => true
  | _ => false

def check (ss : List Statement) : Bool :=
  ss.any creates && ss.any asserts && (execute ArrayScripts.initial ss).isSome

end JsProof.Test262.LiteralScripts
