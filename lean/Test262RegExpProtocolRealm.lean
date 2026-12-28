import Test262RegExpThrow

/-! Common ordinary realm for fresh literals and use of the methods
through Function.prototype.call. Well-known symbol identities are
shared by the property names and the computed call expressions. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpProtocol
open Objects
open Values (Datum)
open RegExpMatch (Lookup resolve Resolved resolved)
open RegExpIterator (globalId symbolId callId functionPrototype)
open StringScripts (World proto)
open PrimitiveHome (key)

inductive Kind where
  | search | matches | replace | split
  deriving Lean.ToExpr, Repr, DecidableEq

def Kind.symbol : Kind → Symbols.Constant
  | .search => .search
  | .matches => .matching
  | .replace => .replace
  | .split => .split

def Kind.key (k : Kind) := Key.symbol k.symbol.id

def Kind.index : Kind → ObjectId
  | .search => RegExpThrow.initial.nodes.length
  | .matches => StringFlags.matcher
  | .replace => StringFlags.replace
  | .split => RegExpThrow.initial.nodes.length+1

def add (o : Objects.Object) (k : Kind) :=
  o.put (key k.symbol.name) (.data (.symbol k.symbol.id) false false false)

def initial : World :=
  let h := RegExpThrow.initial
  let symbols := (h.node symbolId).getD {}
  let obj := (h.node StringFlags.prototype).getD {}
  let origin := (obj.put Kind.search.key (BoxedBrand.link Kind.search.index)).put
    Kind.split.key (BoxedBrand.link Kind.split.index)
  let t := h.setNode symbolId (add (add (add symbols .search) .split) .replace)
  let v := t.setNode StringFlags.prototype origin
  let f := proto functionPrototype
  let u := (v.setNode Kind.matches.index f).setNode Kind.replace.index f
  ((u.allocate f).2.allocate f).2

def Kind.name (k : Kind) := RegExpMatch.symbol k.symbol.name k.symbol.id

def Kind.path (k : Kind) (i : ObjectId) : List Lookup :=
  k.name ++ [⟨i,k.key,.object k.index⟩]

def Kind.loan (k : Kind) : List Lookup :=
  [⟨globalId,PrimitiveHome.key "RegExp",.object StringMatchIterator.ctor⟩,
   ⟨StringMatchIterator.ctor,PrimitiveHome.key "prototype",.object StringFlags.prototype⟩] ++
   k.path StringFlags.prototype ++ [⟨k.index,PrimitiveHome.key "call",.object callId⟩]

theorem installed (k : Kind) : Resolved initial k.loan := by
  cases k <;> exact resolved rfl

theorem literal (pat : RegExpSyntax.Literal) (k : Kind) :
    let (c,h) := RegExpCursor.create pat initial
    Resolved h (k.path c.id) := by
  cases k <;> exact resolved rfl

inductive Operand where
  | primitive (d : Datum)
  | symbol (k : Kind)
  | reference
  deriving Lean.ToExpr

abbrev Slot := Option Objects.Value

def Operand.eval (h : World) (slot : Slot) : Operand → Option Objects.Value
  | .primitive d => some (.primitive d)
  | .symbol k => if resolve h k.name then some (.symbol k.symbol.id) else none
  | .reference => slot

inductive Evaluated (h : World) (slot : Slot) : Operand → Objects.Value → Prop where
  | primitive : Evaluated h slot (.primitive d) (.primitive d)
  | symbol : Resolved h k.name → Evaluated h slot (.symbol k) (.symbol k.symbol.id)
  | reference : slot = some v → Evaluated h slot .reference v

theorem evaluated (ok : Operand.eval h slot x = some v) : Evaluated h slot x v := by
  cases x with
  | primitive => cases ok;exact .primitive
  | reference => exact .reference ok
  | symbol k =>
    rw [Operand.eval] at ok
    split at ok
    next yes => cases ok;exact .symbol (resolved yes)
    next => cases ok

end JsProof.Test262.RegExpProtocol
