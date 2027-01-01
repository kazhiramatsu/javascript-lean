import FlowPromiseSurfaceLookup

/-! Query expressions evaluate their operand before length, name, typeof
or instanceof. Both operands of an equality use the unmodified store. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.PromiseSurfaceComposition
open PromiseSurface
open Objects (ObjectId Key)
open GeneratorMeta (Store key)
open Flow.Linear
open Flow.Linear.Query (eval)
open GeneratorMeta (flag str functionCtor)

def member (h : World) (x : Query.Op V) (k : Key) : Query.Op V :=
  x.bind fun
    | .object i => slotValue h i k
    | _ => .blocked "object required"

def instanceOf (h : World) (x : Query.Op V) (ctor : ObjectId) : Query.Op V :=
  x.bind fun v => fetch (h.instanceTest v ctor) fun b => .done (flag b)

def term (s : Start) : PromiseSurface.Expr → Query.Op V
  | .literal d => .done (.primitive d)
  | .ctor => .done (.object ctor)
  | .proto => slotValue s.world ctor (key "prototype")
  | .instance => fetch (s.data.map Objects.Value.object) .done
  | .fromDesc setter => fetch (accessor s.world setter) .done
  | .method inst m => fetch (if inst then s.data else some proto) fun i =>
      slotValue s.world i (key m.name)
  | .parent => fetch (s.world.parent proto) .done
  | .objectPrototype => slotValue s.world objectCtor (key "prototype")
  | .species => slotValue s.world ctor speciesKey
  | .protoCtor => slotValue s.world proto (key "constructor")
  | .toStringTag => slotValue s.world proto GeneratorMeta.tag
  | .arity x => member s.world (term s x) (key "length")
  | .name x => member s.world (term s x) (key "name")
  | .kind x => (term s x).bind fun v => .done (str (s.world.typeof v))
  | .function x => instanceOf s.world (term s x) functionCtor
  | .inherits x => instanceOf s.world (term s x) objectCtor

theorem term_eq (s : Start) (x : PromiseSurface.Expr) : eval (term s x) = x.read s := by
  induction x with
  | literal | ctor => rfl
  | proto | objectPrototype | species | protoCtor | toStringTag => exact slot_eq ..
  | «instance» | fromDesc | parent => exact Query.read _
  | method inst m =>
    rw [term,Query.lookup,PromiseSurface.Expr.read]
    cases inst with
    | false => exact slot_eq ..
    | true =>
      cases s.data with
      | none => rfl
      | some _ => exact slot_eq ..
  | name x ih | arity x ih =>
    rw [term,member,Query.bind,ih,PromiseSurface.Expr.read]
    cases x.read s with
    | none => rfl
    | some v =>
      cases v with
      | object => exact slot_eq ..
      | _ => rfl
  | kind x ih =>
    rw [term,Query.bind,ih,PromiseSurface.Expr.read]
    rfl
  | function x ih | inherits x ih =>
    rw [term,instanceOf,Query.bind,ih,PromiseSurface.Expr.read]
    cases x.read s with
    | none => rfl
    | some v =>
      dsimp only [Option.bind_eq_bind,Option.bind]
      rw [Query.lookup]; rfl

def compare (s : Start) (x y : PromiseSurface.Expr) (op : V → V → Bool) : Query.Op Unit :=
  (term s x).bind fun a => (term s y).bind fun b => insist (op a b) (.done ())

theorem compare_iff (s : Start) (x y : PromiseSurface.Expr) (op : V → V → Bool) :
    eval (compare s x y op) = some () ↔
      (x.read s).any (fun a => (y.read s).any (op a)) = true := by
  rw [compare,Query.bind,term_eq]
  cases x.read s with
  | none => constructor <;> intro h <;> cases h
  | some a =>
    dsimp only [Option.bind_eq_bind,Option.bind,Option.any]
    rw [Query.bind,term_eq]
    cases y.read s with
    | none => constructor <;> intro h <;> cases h
    | some b =>
      dsimp only [Option.bind_eq_bind,Option.bind,Option.any]
      cases op a b with
      | false => constructor <;> intro h <;> cases h
      | true => exact ⟨fun _ => rfl,fun _ => rfl⟩

def check (s : Start) : Check → Query.Op Unit
  | .same x y => compare s x y Properties.same
  | .different x y => compare s x y fun a b => !Properties.same a b
  | .order => fetch (s.world.heap.node ctor) fun o =>
      insist (ProxyCreate.ordered (names o)) (.done ())

theorem check_iff (s : Start) (c : Check) : eval (check s c) = some () ↔ c.holds s = true := by
  cases c with
  | same x y => exact compare_iff s x y Properties.same
  | different x y => exact compare_iff s x y fun a b => !Properties.same a b
  | order =>
    rw [check,Check.holds]
    cases s.world.heap.node ctor with
    | none => constructor <;> intro h <;> cases h
    | some o =>
      dsimp only [fetch,Option.any]
      cases ProxyCreate.ordered (names o) with
      | false => constructor <;> intro h <;> cases h
      | true => exact ⟨fun _ => rfl,fun _ => rfl⟩

end JsProof.Test262.PromiseSurfaceComposition
