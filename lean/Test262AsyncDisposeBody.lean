import Test262AsyncDisposeState

/-!
The fresh arguments record exposes length even for borrowed calls.
A throw from the getter or the body retains the counter update and
the exact newly constructed reason. A returning async function resolves
only an ordinary object on a chain with no then property.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncDispose
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Assignment.Closing (Hooks returnKey)
open GeneratorMeta (Probe ascii)
open ArrayCallback (argumentRecord argument_length indexValue)

def regular (h : World) (args : List V) (done : Bool) : Option (Outcome Data V) := do
  let (promise,t) := allocate h
  let some (.data n _ _ _) := (argumentRecord root args).own Assign.lengthKey | none
  let state := {t.extra with arguments:=n,called:=true}
  let (id,u) := ({t with extra:=state} : World).allocate
    (ordinary.put (key "done") (.fresh (flag done)))
  let .primitive .undef ← getValue u id (key "then") | none
  return (.normal (.object promise.address),← settle u promise.promise (.fulfilled (.object id)))

def bump (h : World) : World := {h with extra:={h.extra with count:=h.extra.count+1}}

def raise (h : World) (promise : Bool) : Option (Outcome Data V) := do
  -- The source has one postfix increment from +0. Restrict the
  -- exact natural-number representation of this operation to that case.
  guard (h.extra.count = 0)
  let t := bump h
  if promise then guard (getValue t promiseCtor (key "reject") = some (.object rejectFn))
  let .object proto ← getValue t catchCtor (key "prototype") | none
  let (i,u) := t.allocate {prototype:=some proto}
  let v : World := {u with extra:={u.extra with reason:=some i}}
  if promise then
    let (c,w) ← settleNew v (.rejected (.object i))
    return (.normal (.object c.address),w)
  else return (.throwValue (.object i),v)

def body (p : Plan) (args : List V) (h : World) : Option (Outcome Data V) :=
  match p with
  | .absent => none
  | .method done => regular h args done
  | .getter | .thrown => raise h false
  | .rejected => raise h true

def enter (h : World) (f : Nat) (receiver : V) (args : List V) : World :=
  {h with extra:={h.extra with calls:=List.append h.extra.calls [(f,receiver,args)]}}

def hooks (p : Plan) : Hooks Data where
  callable _ f := decide (f = returnFn)
  call f receiver args h :=
    if f = returnFn then
      (body p args (enter h f receiver args)).getD (.typeError,h)
    else (.typeError,h)

def attempted (p : Plan) (h : World) :=
  decide (h.extra.calls = [(returnFn,.object p.receiver,[])])

theorem argument_read (args : List V) : (argumentRecord root args).own Assign.lengthKey =
    some (.data (indexValue args.length) true false true) := argument_length _ _

theorem thrown {h : World} (zero : h.extra.count = 0)
    (known : getValue (bump h) catchCtor (key "prototype") = some (.object catchProto)) :
    ∃ t, raise h false = some (.throwValue (.object h.nodes.length),t) ∧
      t.extra.count = 1 ∧ t.extra.reason = some h.nodes.length ∧
      t.node h.nodes.length = some {prototype:=some catchProto} := by
  unfold raise
  rw [zero]

  -- Retain the heap on abrupt completion.
  dsimp only
  rw [known]
  exact ⟨_,rfl,by show h.extra.count + 1 = 1;rw [zero],rfl,
    Heap.node_allocate (bump h) {prototype:=some catchProto}⟩

end JsProof.Test262.AsyncDispose
