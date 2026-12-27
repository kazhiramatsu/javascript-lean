import Test262MemberIdentifierRead

/-!
A plain assignment uses the binding once as a receiver. The lexical
form distinguishes object creation, method allocation and an optional
call to a separate arrow with a captured lexical binding.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.MemberIdentifier
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open Objects.Compound.Property (Expression)


structure Frame where
  name : String
  id : ObjectId
  call : Option ObjectId
  path : Access
  rhs : V
  query : Option Query
  heap : World

def callable (title : String) : Object :=
  (ObjectBox.functionObject 0).put (key "name") (.data (str title) false false true)

def Program.frame : Program → Frame
  | .plain x name v query =>
    let (id,h) := ObjectBox.initial.allocate {prototype := some ObjectBox.Brand.ordinary.prototype}
    ⟨x,id,none,.dot name,v,some query,put h x (.object id)⟩
  | .complex k old called access rhs =>
    let start := put ObjectBox.initial "v" (.primitive (.text k))
    let o : Object := {prototype := some ObjectBox.Brand.ordinary.prototype}
    let first := o.put (.string k) (.fresh old)
    let (id,t) := start.allocate first
    let (method,u) := t.allocate (callable "f")
    let defined := u.setNode id (first.put (key "f") (.fresh (.object method)))
    let (arrow,last) := (put defined "o" (.object id)).allocate (callable "f")
    ⟨"o",id,if called then some arrow else none,access,rhs,none,put last "f" (.object arrow)⟩

def Frame.authorized (f : Frame) (h : World) : Option Unit := do
  if let some arrow := f.call then
    guard (decide (ObjectBox.lookup h "f" = some (.object arrow)))
    guard (decide (h.node arrow = some (callable "f")))

def Frame.base (f : Frame) (h : World) : Option (Outcome State V) := do
  f.authorized h
  let receiver ← ObjectBox.lookup h f.name
  guard (decide (receiver = .object f.id))
  return (.normal receiver,h)

def Frame.index (f : Frame) (h : World) : Option (Outcome State V) := do
  match f.path with
  | .dot name => return (.normal (str name),h)
  | .computed =>
    let .primitive (.text k) ← ObjectBox.lookup h "v" | none
    return (.normal (.primitive (.text k)),h)

def Frame.selected (f : Frame) : Option Text := do
  let (.normal (.primitive (.text k)),_) ← f.index f.heap | none
  return k

def Frame.actions (f : Frame) (strict : Bool) :=
  Objects.Assignment.Property.actions CompoundAccess.plain strict f.base f.index
    (CompoundAccess.constant f.rhs)

def calls : Calls State := CompoundAccess.plain.calls

def observe (h : World) (id : ObjectId) (name : Text) : Option Query → Option Unit
  | none => some ()
  | some q => do
    guard (decide (q.property = name))
    let (.normal actual,_) ← Objects.get calls h id (.string q.property) (.object id) h.nodes.length
      | none
    guard (decide (actual = q.expected))

def Frame.run (f : Frame) (strict : Bool) : Option World := do
  let (.normal result,t) ← Objects.Assignment.run (f.actions strict) f.heap | none
  guard (decide (result = f.rhs))
  let name ← f.selected
  let o ← t.node f.id
  guard (decide (o.own (.string name) = some (.fresh f.rhs)))
  observe t f.id name f.query
  return t

def Program.run (strict : Bool) (p : Program) := p.frame.run strict
def Program.check (strict : Bool) (p : Program) := (p.run strict).isSome
def Program.both (p : Program) := p.check false && p.check true

theorem unchanged_lookup {f : Frame} {h : World} {key : Text} :
    f.index h = some (.normal (.primitive (.text key)),h) ↔
      (match f.path with
      | .dot x => GeneratorMeta.ascii x = key
      | .computed => ObjectBox.lookup h "v" = some (.primitive (.text key))) := by
  unfold Frame.index
  cases f.path with
  | dot x =>
    constructor
    · intro ok; cases ok; rfl
    · intro ok; dsimp only at ok; rw [← ok];rfl
  | computed =>
    constructor
    · intro ok
      obtain ⟨v,read,done⟩ := unpack ok
      cases v <;> try cases done
      rename_i d
      cases d <;> cases done
      exact read
    · intro ok
      dsimp only at ok
      rw [ok]; rfl
end JsProof.Test262.MemberIdentifier
