import Test262PrivateScopeBuild

/-!
Public method selection uses an ordinary prototype search. For .call
the function is selected before the receiver is replaced. All arguments
are literals or effect-free reads of previously created object bindings.
Only a successful search for an absent method can produce noPublicMethod.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.PrivateScope
open Values Objects

def Argument.eval (h : Store) : Argument → Option Objects.Value
  | .literal d => some (.primitive d)
  | .object path => (path.eval h).map Objects.Value.object

def actuals (h : Store) : List Argument → Option (List Objects.Value)
  | [] => some []
  | a :: tail => do
    let v ← a.eval h
    return v :: (← actuals h tail)

def Rebind.eval (h : Store) (source : ObjectId) : Rebind → Option (ObjectId × Store)
  | .same => some (source,h)
  | .fresh => some (h.allocate {})
  | .other path => do return (← path.eval h,h)

def Closure.run (c : Closure) (fs : Functions) (h : Store) (receiver : ObjectId)
    (args : List Objects.Value) : Option (Reply × Store) := do
  let req ← c.prepare receiver args
  req.execute fs h

def Applied (c : Closure) (fs : Functions) (h : Store) (receiver : ObjectId)
    (args : List Objects.Value) (reply : Reply) (next : Store) : Prop :=
  ∃ req, Prepared c receiver args req ∧ Executed req fs h reply next

theorem applied {c : Closure} {fs h receiver args reply next}
    (ok : c.run fs h receiver args = some (reply,next)) :
    Applied c fs h receiver args reply next := by
  rw [Closure.run] at ok
  obtain ⟨req,pre,done⟩ := splitBind ok
  exact ⟨req,prepared pre,executed done⟩

def methodId : Descriptor → Option ObjectId
  | .data (.object fid) .. => some fid
  | _ => none

def Call.invoke (c : Call) (s : State) : Option (Reply × Store) := do
  let base ← c.source.eval s.heap
  let key ← nameKey c.method
  let found ← search s.heap base key s.heap.nodes.length
  let vs ← actuals s.heap c.args
  match found with
  | none =>
    if c.receiver == .same then return (.error .noPublicMethod,s.heap)
    else none
  | some found =>
    let fid ← methodId found.descriptor
    let fn ← lookup fid s.gates
    let (receiver,before) ← c.receiver.eval s.heap base
    fn.run s.functions before receiver vs

inductive Dispatch (c : Call) (s : State) (base : ObjectId) (key : Key)
    (vs : List Objects.Value) : Reply → Store → Prop where
  | absent : Search s.heap base key s.heap.nodes.length none → c.receiver = .same →
      Dispatch c s base key vs (.error .noPublicMethod) s.heap
  | applied : Search s.heap base key s.heap.nodes.length (some result) →
      methodId result.descriptor = some fid → lookup fid s.gates = some fn →
      c.receiver.eval s.heap base = some (receiver,before) →
      Applied fn s.functions before receiver vs reply next →
      Dispatch c s base key vs reply next

def Invoked (c : Call) (s : State) (reply : Reply) (next : Store) : Prop :=
  ∃ base key vs, c.source.eval s.heap = some base ∧ nameKey c.method = some key ∧
    actuals s.heap c.args = some vs ∧ Dispatch c s base key vs reply next

theorem invoked {c : Call} {s reply next} (ok : c.invoke s = some (reply,next)) :
    Invoked c s reply next := by
  rw [Call.invoke] at ok
  obtain ⟨base,path,ok⟩ := splitBind ok
  obtain ⟨key,named,ok⟩ := splitBind ok
  obtain ⟨found,searched,ok⟩ := splitBind ok
  obtain ⟨vs,args,ok⟩ := splitBind ok
  refine ⟨base,key,vs,path,named,args,?_⟩
  cases found with
  | none =>
    change (if c.receiver == .same then some (Reply.error .noPublicMethod,s.heap)
            else none) = some (reply,next) at ok
    split at ok
    · rename_i same
      cases ok
      exact .absent (search_iff.mpr searched) (beq_iff_eq.mp same)
    · cases ok
  | some found =>
    obtain ⟨fid,selected,ok⟩ := splitBind ok
    obtain ⟨fn,entry,ok⟩ := splitBind ok
    obtain ⟨⟨receiver,before⟩,bound,ok⟩ := splitBind ok
    exact .applied (search_iff.mpr searched) selected entry bound (applied ok)

theorem Dispatch.missed {c s base key vs next}
    (d : Dispatch c s base key vs (.error .noPublicMethod) next) :
    Search s.heap base key s.heap.nodes.length none ∧ next = s.heap := by
  cases d with
  | absent miss => exact ⟨miss,rfl⟩
  | applied _ _ _ _ action =>
    obtain ⟨_,_,ran⟩ := action
    exact False.elim ran.private_cause

theorem Dispatch.brand {c s base key vs next}
    (d : Dispatch c s base key vs (.error .missingBrand) next) :
    ∃ fid fn receiver before req, lookup fid s.gates = some fn ∧
      c.receiver.eval s.heap base = some (receiver,before) ∧ Prepared fn receiver vs req ∧
      findSlot before req.address = none ∧ req.raw s.functions before = some (.typeError,next) := by
  cases d with
  | applied _ _ selected bound action =>
    obtain ⟨req,pre,ran⟩ := action
    have missing := ran.brand
    cases ran with
    | failed failed => exact ⟨_,_,_,_,req,selected,bound,pre,missing,failed⟩

-- Undefined computations receive the inert abrupt marker. They cannot
-- discharge a successful primitive read.
def getterReply (h : Store) : Option (Reply × Store) → Outcome Memory Objects.Value
  | some (.value v,next) => (.normal (.primitive v),next)
  | some (.error _,next) => (.typeError,next)
  | none => (.throwValue .undef,h)

def getter (s : State) : Calls Memory := fun fid receiver args h =>
  match lookup fid s.gates,receiver with
  | some fn,.object receiver =>
    getterReply h (fn.run s.functions h receiver args)
  | _,_ => (.throwValue .undef,h)

theorem getter_applied {s fid base h v next}
    (ok : getter s fid (.object base) [] h = (.normal (.primitive v),next)) :
    ∃ fn, lookup fid s.gates = some fn ∧ Applied fn s.functions h base [] (.value v) next := by
  unfold getter at ok
  cases selected : lookup fid s.gates with
  | none => rw [selected] at ok; cases ok
  | some fn =>
    rw [selected] at ok
    change getterReply h (fn.run s.functions h base []) = _ at ok
    refine ⟨fn,rfl,?_⟩
    cases ran : fn.run s.functions h base [] with
    | none => rw [ran] at ok; cases ok
    | some pair =>
      rcases pair with ⟨reply,after⟩
      rw [ran] at ok
      cases reply with
      | value d => cases ok; exact applied ran
      | error why => cases ok

def Expr.observe (s : State) : Expr → Option (Datum × Store)
  | .call req => do
    let (.value d,next) ← req.invoke s | none
    return (d,next)
  | .read path name => do
    let base ← path.eval s.heap
    let key ← nameKey name
    let (.normal (.primitive d),next) ←
      Objects.get (getter s) s.heap base key (.object base) s.heap.nodes.length | none
    return (d,next)

inductive Observed (s : State) : Expr → Datum → Store → Prop where
  | call : Invoked c s (.value d) h → Observed s (.call c) d h
  | read : path.eval s.heap = some base → nameKey name = some key →
      Get (getter s) s.heap base key (.object base) s.heap.nodes.length (.normal (.primitive d),h) →
      Observed s (.read path name) d h

theorem observed {s expr d h} (ok : Expr.observe s expr = some (d,h)) :
    Observed s expr d h := by
  cases expr with
  | call req =>
    rw [Expr.observe] at ok
    obtain ⟨⟨reply,next⟩,ran,ok⟩ := splitBind ok
    cases reply with
    | error _ => cases ok
    | value v => cases ok; exact .call (invoked ran)
  | read path name =>
    rw [Expr.observe] at ok
    obtain ⟨base,resolved,ok⟩ := splitBind ok
    obtain ⟨key,named,ok⟩ := splitBind ok
    obtain ⟨⟨status,next⟩,read,ok⟩ := splitBind ok
    cases status with
    | normal v =>
      cases v with
      | primitive value => cases ok; exact .read resolved named (get_iff.mpr read)
      | _ => cases ok
    | _ => cases ok
end JsProof.Test262.Classes.PrivateScope
