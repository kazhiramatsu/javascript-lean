import Test262ObjectCreateHooks

/-!
Expressions execute left to right. Setter/getter callbacks receive the
original base via the ordinary internal methods. The fresh constructors
project only the named and enumerable fields visible to this grammar.
Strings retain their own index descriptors.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectCreate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (Brand)
open ObjectLineage (builtin objectParent functionParent mathId jsonId globalId extraPrototype)

def allocate (h : World) (o : Object) : V × World :=
  (.object h.nodes.length,(h.allocate o).2)

def built (ctor : String) (args : List V) : Option Object := do
  let proto ← builtinPrototype ctor
  match ctor,args with
  | "Boolean",[.primitive (.flag b)] => Assign.wrapper (fun _ => some proto) (flag b)
  | "Number",[.primitive (.number n)] =>
    Assign.wrapper (fun _ => some proto) (.primitive (.number n))
  | "String",[] => Assign.wrapper (fun _ => some proto) (str "")
  | "String",[.primitive (.text s)] => Assign.wrapper (fun _ => some proto) (.primitive (.text s))
  | "Date",[.primitive (.number _)] | "RegExp",[] => return {prototype := some proto}
  | _,_ => none

def construction (h : World) (ctor : String) (args : List V) : Option (V × World) := do
  if (builtin ctor).isSome then return allocate h (← built ctor args)
  guard args.isEmpty
  let .object i ← h.extra.lookup ctor | none
  match ← h.extra.callback i with
  | .sum | .leaf .empty =>
    -- With no arguments, a + b is NaN. Ordinary [[Construct]] ignores
    -- this primitive just as it ignores the empty body's undefined.
    let (.normal (.object proto),t) ← Objects.get hooks.call h i (key "prototype")
      (.object i) h.nodes.length | none
    guard (proto != globalId)
    return allocate t {prototype := some proto}
  | _ => none

def argumentsObject (h : World) : V × World :=
  let i := h.nodes.length
  let t := (h.allocate ordinary).2
  (.object i,{t with extra := {h.extra with arguments := i::h.extra.arguments}})

def evaluate (h : World) : Expr → Option (V × World)
  | .literal v => some (v,h)
  | .ref b => do return (← resolve h.extra b,h)
  | .blank => some (allocate h ordinary)
  | .put earlier k expr => do
    let (.object i,t) ← evaluate h earlier | none
    let (v,u) ← evaluate t expr
    let o ← u.node i
    return (.object i,u.setNode i (o.put k (.fresh v)))
  | .function fx => some (register h h.extra fx)
  | .array => do return allocate h (← Arrays.literal (some Brand.array.prototype) [])
  | .arguments => some (argumentsObject h)
  | .construct ctor args => construction h ctor args
  | .own b k => do
    let i ← address h b
    guard (← Lineage.contains h i Brand.ordinary.prototype)
    let o ← h.node i
    return (flag (o.own k).isSome,h)
  | .lookup b k => do
    let i ← address h b
    let (.normal v,t) ← Objects.get hooks.call h i k (.object i) h.nodes.length | none
    return (v,t)
  | .snapshot b k => do
    let i ← address h b
    let o ← h.node i
    match o.own k with
    | some desc => return allocate h (DescriptorScripts.attributes desc)
    | none => return (.undef,h)
  | .typeOf x => do
    let (v,t) ← evaluate h x
    return (typeof t v,t)
  | .strict x y => do
    let (a,t) ← evaluate h x
    let (b,u) ← evaluate t y
    return (flag (ObjectBox.strict a b),u)
  | .both x y => do
    let (a,t) ← evaluate h x
    if ObjectBox.truth a then evaluate t y else some (a,t)

structure Input where
  prototype : Option ObjectId
  source : Option ObjectId
  heap : World
  deriving Repr, Lean.ToExpr

def arguments (h : World) (spec : Create) : Option Input := do
  let (proto,t) := if spec.nullProto then (none,h)
    else (some h.nodes.length,(h.allocate ordinary).2)
  let some expr := spec.properties | return ⟨proto,none,t⟩
  let (v,u) ← evaluate t expr
  match v with
  | .object i =>
    guard (i != globalId)
    return ⟨proto,some i,u⟩
  | .primitive .undef => return ⟨proto,none,u⟩
  | _ => none
end JsProof.Test262.ObjectCreate
