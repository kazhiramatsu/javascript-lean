import Test262ObjectLiteralSyntax
import ObjectRules
import Test262PropertyHelper

/-!
Ordinary Script global projection. Every supported top-level var creates
an own data property before any initializer. Existing global bindings
are excluded by the reader, with a deliberate exception for an inherited
__proto__ property. No binding lookup treats that accessor as a local.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ObjectLiteral
open Values Objects

abbrev V := Objects.Value

structure Extra where
  literals : List ObjectId := []
  descriptors : List ObjectId := []
  callbacks : List (ObjectId × Body) := []
  anonymous : List ObjectId := []
  nameless : List ObjectId := []
  symbolCount : Nat := 0
  deriving Repr

abbrev Store := Heap Extra

def root : ObjectId := 0
def global : ObjectId := 1
def toStringId : ObjectId := 2
def ownId : ObjectId := 3

def key (x : String) : Key := .string (unitCodes x)

def rootObject : Object :=
  (({} : Object).put (key "toString") (.data (.object toStringId) true false true)).put
    (key "hasOwnProperty") (.data (.object ownId) true false true)

def ordinary : Object := {prototype := some root}

def reserved : List Statement → Object
  | [] => ordinary
  | .declare x _::rest => (reserved rest).put (key x) (.data .undef true true false)
  | _::rest => reserved rest

def initial (steps : List Statement) : Store :=
  ⟨[rootObject,reserved steps,{},{}],{}⟩

def lookup (h : Store) (x : String) : Option V := do
  let o ← h.node global
  let some (.data v true true false) := o.own (key x) | none
  return v

def bind (h : Store) (x : String) (v : V) : Option Store := do
  let o ← h.node global
  let some (.data _ true true false) := o.own (key x) | none
  return h.setNode global (o.put (key x) (.data v true true false))

theorem declaration (x : String) (rhs : Option Initial) (rest : List Statement) :
    lookup (initial (.declare x rhs :: rest)) x = some .undef := by
  change (match ((reserved rest).put (key x) (.data .undef true true false)).own (key x) with
    | some (.data v true true false) => some v
    | _ => none) = _
  rw [Object.own_put]

theorem written {h x v t} (ok : bind h x v = some t) :
    ∃ o old, h.node global = some o ∧ o.own (key x) = some (.data old true true false) ∧
      t = h.setNode global (o.put (key x) (.data v true true false)) ∧
      lookup t x = some v ∧ ∀ i, i ≠ global → t.node i = h.node i := by
  rw [bind] at ok
  obtain ⟨o,node,ok⟩ := Defaults.splitBind ok
  change (match o.own (key x) with
    | some (.data _ true true false) =>
      some (h.setNode global (o.put (key x) (.data v true true false)))
    | _ => none) = some t at ok
  split at ok
  · rename_i old present
    cases ok
    refine ⟨o,old,node,present,rfl,?_,?_⟩
    · rw [lookup,Heap.node_setNode node]
      change (match (o.put (key x) (.data v true true false)).own (key x) with
        | some (.data val true true false) => some val
        | _ => none) = _
      rw [Object.own_put]
    · intro i separate
      exact Heap.node_setNode_other _ separate _
  · cases ok

theorem shadow_inherited (rhs : Option Initial) (rest : List Statement) (v : V) :
    let h := initial (.declare "__proto__" rhs :: rest)
    ∃ t, bind h "__proto__" v = some t ∧ lookup t "__proto__" = some v ∧
      t.node root = h.node root := by
  let h := initial (.declare "__proto__" rhs :: rest)
  let o := reserved (.declare "__proto__" rhs :: rest)
  have own : o.own (key "__proto__") = some (.data .undef true true false) := Object.own_put ..
  have hit : bind h "__proto__" v =
      some (h.setNode global (o.put (key "__proto__") (.data v true true false))) := by
    have node : h.node global = some o := rfl
    rw [bind,node]
    change (match o.own (key "__proto__") with
      | some (.data _ true true false) =>
        some (h.setNode global (o.put (key "__proto__") (.data v true true false)))
      | _ => none) = _
    rw [own]
  obtain ⟨_,_,_,_,_,read,frame⟩ := written hit
  exact ⟨_,hit,read,frame root (by decide)⟩

def Ref.eval (h : Store) (arg : Option String) (actual : V) : Ref → Option V
  | .value v => some (.primitive v)
  | .name x => if arg = some x then some actual else lookup h x

def Body.eval (h : Store) (actual : V) (body : Body) : Option (V × Store) := do
  let v ← body.result.eval h body.argument actual
  let t ← match body.destination with
    | none => some h
    | some x => bind h x v
  return (if body.returns then v else .undef,t)

def callback (h : Store) (f : ObjectId) : Option Body := h.extra.callbacks.lookup f

def invoke : Calls Extra := fun f _ args h =>
  match (callback h f).bind (Body.eval h (args.head?.getD .undef)) with
  | some (v,t) => (.normal v,t)
  | none => (.typeError,h)

theorem callback_effect {h f v t args receiver}
    (ok : invoke f receiver args h = (.normal v,t)) :
    ∃ body, callback h f = some body ∧ body.eval h (args.head?.getD .undef) = some (v,t) := by
  unfold invoke at ok
  split at ok
  · rename_i result after ran
    cases ok
    obtain ⟨body,found,did⟩ := Defaults.splitBind ran
    exact ⟨body,found,did⟩
  · cases ok
end JsProof.Test262.ObjectLiteral
