import Test262KeyedEffectsActionLaws

/-!
A private projection of the other object. Its three observable properties
are ordinary data or real getter descriptors. For the class case they
live on the prototype. A size getter allocates the coercion object. The
shared conversion path looks up @@toPrimitive before valueOf.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.KeyedEffects
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
abbrev World := Heap Effects

structure Layout where
  first : ObjectId
  inherited : Bool

def Layout.sizeGetter (p : Layout) := p.first
def Layout.hasGetter (p : Layout) := p.first+1
def Layout.keysGetter (p : Layout) := p.first+2
def Layout.convertFn (p : Layout) := p.first+3
def Layout.hasFn (p : Layout) := p.first+4
def Layout.keysFn (p : Layout) := p.first+5
def Layout.owner (p : Layout) := p.first+6
def Layout.self (p : Layout) := if p.inherited then p.first+7 else p.owner

def layout (s : KeyedTable.State) (arg : Protocol) : Layout :=
  ⟨s.heap.nodes.length,arg.coerced.isSome⟩

def prop (getter : Bool) (id : ObjectId) (v : V) (inherited : Bool) : Descriptor :=
  if getter then .accessor (some id) none (!inherited) true else .fresh v

def owner (p : Layout) (arg : Protocol) : Object :=
  let a := prop arg.coerced.isSome p.sizeGetter (.primitive (.number arg.count)) p.inherited
  let b := prop arg.getHas.isSome p.hasGetter (.object p.hasFn) p.inherited
  let c := prop arg.getKeys.isSome p.keysGetter (.object p.keysFn) p.inherited
  let o := KeyedTable.object.put Keyed.sizeKey a
  (o.put Keyed.hasKey b).put Keyed.keysKey c

def realm (s : KeyedTable.State) (arg : Protocol) (xs : Keyed.Table) : World :=
  let p := layout s arg
  let node := owner p arg
  let receivers := if p.inherited then [node,Boxing.blank p.owner] else [node]
  let methods := List.replicate 6 (ObjectBox.functionObject 0)
  ⟨(s.heap.nodes ++ methods) ++ receivers,{live := xs}⟩

def event (h : World) (label : Text) : World := {h with extra := h.extra.log label}
def notes (h : World) (es : List Edit) : World := {h with extra := applyAll h.extra es}

def sizeObject (p : Layout) := KeyedTable.object.put Conversion.valueOfKey (.fresh (.object p.convertFn))

def getter (p : Layout) (arg : Protocol) : Calls Effects := fun fn self args h =>
  if self = .object p.self ∧ args = [] then
    if fn = p.sizeGetter then
      match arg.coerced with
      | some (getLabel,_) =>
        let (id,t) := (event h getLabel).allocate (sizeObject p)
        (.normal (.object id),t)
      | none => (.typeError,h)
    else if fn = p.hasGetter then
      match arg.getHas with
      | some es => (.normal (.object p.hasFn),notes h es)
      | none => (.typeError,h)
    else if fn = p.keysGetter then
      match arg.getKeys with
      | some es => (.normal (.object p.keysFn),notes h es)
      | none => (.typeError,h)
    else (.typeError,h)
  else (.typeError,h)

def get (p : Layout) (arg : Protocol) (h : World) (id : ObjectId) (k : Key) :=
  Objects.get (getter p arg) h id k (.object id) h.nodes.length

def convertCall (p : Layout) (arg : Protocol) (h : World) (fn self : V) (args : List V) :
    Option (Outcome Effects V) := do
  let some (_,tag) := arg.coerced | none
  let .object id := self | none
  guard (decide (fn = .object p.convertFn ∧ args = []))
  let some ⟨_,.data actual ..⟩ ← Objects.search h id Conversion.valueOfKey h.nodes.length | none
  guard (decide (actual = fn))
  return (.normal (.primitive (.number arg.count)),event h tag)

def conversion (p : Layout) (arg : Protocol) : Conversion.Operations Effects where
  get := get p arg
  callable _ x := decide (x = .object p.convertFn)
  call := convertCall p arg

def numeric (p : Layout) (arg : Protocol) : Strings.Ops Effects where
  codec := ⟨fun _ => none,fun _ => none,NumericText.toNumber⟩
  conversion := conversion p arg
  toPrimitive := Symbols.Constant.toPrimitive.id
  isRegExp _ _ := none

def ops (p : Layout) (arg : Protocol) : Keyed.RecordOps Effects where
  read := get p arg
  number := Strings.toNumber (numeric p arg)
  callable _ i := decide (i = p.hasFn ∨ i = p.keysFn)
  range h :=
    let (id,t) := h.allocate KeyedTable.object
    (.object id,t)

def acquire (s : KeyedTable.State) (arg : Protocol) (i : ObjectId) (xs : Keyed.Table) :
    Option (Keyed.Record × World) := do
  let p := layout s arg
  let (.normal r,h) ← Keyed.prepare (ops p arg) (KeyedTable.slots s) (realm s arg xs)
      (.object i) (.object p.self) | none
  guard (decide (r.has = p.hasFn ∧ r.keys = p.keysFn))
  return (r,h)

def Acquired (s : KeyedTable.State) (arg : Protocol) (xs : Keyed.Table)
    (r : Keyed.Record) (h : World) :=
  let p := layout s arg
  Keyed.ReadRecord (ops p arg) (realm s arg xs) p.self r h ∧ r.has = p.hasFn ∧ r.keys = p.keysFn
end JsProof.Test262.KeyedEffects
