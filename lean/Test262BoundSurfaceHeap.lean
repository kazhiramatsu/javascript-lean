import Test262BoundSurfaceSyntax

/-! A fresh realm projection for the names admitted by this profile.
The host's ordinary function inherits from Function.prototype.
Further operations can update that same prototype after bind. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.BoundSurface
open Objects
open Objects.BoundProperties (Restricted Chain)
open Values (Text Datum)

def put (h : Store) (i : ObjectId) (k : Key) (v : V) : Option Store := do
  let (.normal true,t) ← Objects.set invoke h i k v (.object i) h.nodes.length | none
  return t

theorem put_iff {h t : Store} {i : ObjectId} {k : Key} {v : V} :
    put h i k v = some t ↔ Objects.Set invoke h i k v (.object i) h.nodes.length (.normal true,t) := by
  rw [Objects.set_iff]
  constructor
  · intro ok
    obtain ⟨⟨outcome,_⟩,done,rest⟩ := Assign.bind_some_iff.mp ok
    cases outcome with
    | normal flag => cases flag <;> cases rest;exact done
    | _ => cases rest
  · intro ok
    rw [put,ok]
    rfl

def register (h : Store) (id : ObjectId) (method : Method) :=
  {h with extra := {h.extra with methods := (id,method) :: h.extra.methods}}

def attach (d : Declaration) (h : Store) : Store :=
  let (i,t) := h.allocate (fieldsFree d)
  let u := register t i .ordinary
  {u with extra := {u.extra with captured := some (bound d)}}

def previous (d : Declaration) : Option Store :=
  match d.early with
  | none => some start
  | some f => put start parent (.string f.key) (.primitive f.value)

def create (d : Declaration) : Option Store := do
  let h ← previous d
  guard (h.nodes.length == wrapper)
  return attach d h

theorem new_bound {d : Declaration} {h : Store} (ok : create d = some h) :
    h.node wrapper = some (fieldsFree d) ∧ h.extra.captured = some (bound d) ∧
    callable h wrapper = true := by
  unfold create at ok
  obtain ⟨t,_,after⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨length,eq⟩ := DescriptorScripts.guard_then.mp after
  cases eq
  have id := Nat.eq_of_beq_eq_true length
  refine ⟨?_,rfl,?_⟩
  · rw [← id]
    exact t.node_allocate _
  · change (List.lookup wrapper
      ((t.nodes.length,Method.ordinary) :: t.extra.methods)).isSome = true
    rw [id]
    rfl

theorem inherited (d : Declaration) (k : Restricted) :
    Chain (attach d start) wrapper parent k.key thrower :=
  BoundProperties.initialized_chain (root := root) (arity := d.parameters.length)
    (captured := d.fixed.length) (s := BoundProperties.ascii d.fn) rfl rfl k

theorem blocked_read (d : Declaration) (k : Restricted) :
    Objects.get invoke (attach d start) wrapper k.key (.object wrapper) 6 =
      some (.typeError,attach d start) :=
  BoundProperties.read_throws (inherited d k) rfl 4

theorem blocked_write (d : Declaration) (k : Restricted) (v : V) :
    Objects.set invoke (attach d start) wrapper k.key v (.object wrapper) 6 =
      some (.typeError,attach d start) :=
  BoundProperties.write_throws (inherited d k) v rfl 4

def allocate (h : Store) (method : Method) : V × Store :=
  let (i,t) := h.allocate {prototype := some parent}
  (.object i,register t i method)

def entry (h : Store) : Cell → Key × V × Store
  | .data v => (BoundInvocation.key "value",.primitive v,h)
  | .getter d => (BoundInvocation.key "get",allocate h (.getter d))
  | .setter => (BoundInvocation.key "set",allocate h .setter)
  | .configurable flag => (BoundInvocation.key "configurable",.primitive (.flag flag),h)
  | .enumerable flag => (BoundInvocation.key "enumerable",.primitive (.flag flag),h)
  | .writable flag => (BoundInvocation.key "writable",.primitive (.flag flag),h)

def literal (h : Store) (fields : List Cell) : ObjectId × Store :=
  let (o,t) := fields.foldl (fun (pair : Object × Store) cell =>
    let (name,v,state) := entry pair.2 cell
    (pair.1.put name (.fresh v),state)) ({prototype := some root},h)
  t.allocate o

def define (h : Store) (site : Site) (name : Text) (fields : List Cell) :
    Option (Outcome Extra V) :=
  let (id,t) := literal h fields
  Objects.Properties.defineProperty .object hooks t t.nodes.length
    (.object site.id) (.string name) (.object id)

end JsProof.Test262.BoundSurface
