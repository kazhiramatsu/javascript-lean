import ObjectClassDefine
import Test262RegExpTemplateFactory
import Test262RegExpSubclassPattern

/-! One derived class per script. Method definition creates two own
non-enumerable properties. The implicit derived constructor forwards
both primitive arguments, preserves the newTarget and allocates the
instance with its derived prototype. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpSubclass
open Objects
open Values (Text)
open ClassDefinition (Heritage Selected Defined method)
open StringScripts (World State proto getter)
open RegExpIterator (functionPrototype globalId symbolId)
open RegExpConstructor (protoKey raw ready complete)
open RegExpMatch (Lookup resolve Resolved resolved)
open StringMatchIterator (ctor)
open StringFlags (prototype replacementKey)
open PrimitiveHome (key)
open RegExpTemplate (text)

def symbolPath : List Lookup :=
  [⟨globalId,key "Symbol",.object symbolId⟩,
   ⟨symbolId,key "replace",.symbol (StringEdition.symbol .replace)⟩]

def root : World :=
  let h := RegExpTemplate.initial
  let symbol := (h.node symbolId).getD {}
  h.setNode symbolId (symbol.put (key "replace")
    (.data (.symbol (StringEdition.symbol .replace)) false false false))

def parent : Heritage State :=
  ⟨functionPrototype,fun i => i == ctor,fun h i => get getter h i protoKey (.object i) 3⟩

def home := root.nodes.length
def derived := home+1
def overrideId := home+2
def poison := home+3
def fn := proto functionPrototype
def parentObject : Object := proto prototype [(key "constructor",method derived)]
def base : World := {root with nodes := root.nodes ++
  [parentObject,proto ctor [(protoKey,.data (.object home) false false false)],fn,fn]}
def modified := parentObject.put replacementKey (method overrideId)
def first := base.setNode home modified
def initial := first.setNode home (modified.put Conversion.toStringKey (method poison))

structure Installed : Prop where
  resolved : RegExpTemplate.globalRef.Read root
  heritage : Selected parent root (.object ctor) (.normal ⟨ctor,some prototype⟩,root)
  fresh : root.node home = none
  computed : Resolved base symbolPath
  replace : Defined base home replacementKey (method overrideId) first
  toString : Defined first home Conversion.toStringKey (method poison) initial
  brand : initial.node derived = some (proto ctor [(protoKey,.data (.object home) false false false)])

theorem installed : Installed := by
  refine ⟨get_iff.mpr rfl,ClassDefinition.select_iff.mp rfl,rfl,resolved rfl,?_,?_,rfl⟩
  · exact ClassDefinition.creates (o := parentObject) rfl rfl rfl
  · exact ClassDefinition.creates (o := modified) rfl rfl rfl

def factory : RegExpConstructor.Ops State :=
  {RegExpTemplate.factory with accepts := fun s f => (compile s f).isSome}

def newTarget : Lookup := ⟨derived,protoKey,.object home⟩

structure Frame where
  id : ObjectId
  originalFlags : Text
  pattern : RegExpGlobalNamed.Program

def Frame.scope (x : Frame) : StringFlags.Scope := {slots := [(x.id,x.originalFlags)]}

def Frame.slots (x : Frame) : RegExpDynamic.Slots RegExpGlobalNamed.Program :=
  fun i => if i = x.id then some x.pattern else none

theorem original (x : Frame) :
    x.slots x.id = some x.pattern ∧ StringFlags.original x.scope x.id = some x.originalFlags := by
  constructor
  · rw [Frame.slots,ite_eq_left rfl]
  · rw [StringFlags.original,Frame.scope,List.find?_cons]
    dsimp only
    rw [show (x.id == x.id) = true from Nat.beq_refl _]
    rfl

def create (s f : Text) (h : World) : Option (Frame × World) := do
  if newTarget.check h && Strings.allowed s && Strings.allowed f then
    let c ← h.node derived
    if c.prototype = some ctor then
      let p ← compile s f
      let (j,t) := h.allocate (complete home)
      return (⟨j,f,p⟩,t)
  none

structure Created (s f : Text) (h : World) (x : Frame) (t : World) : Prop where
  superClass : ∃ c, h.node derived = some c ∧ c.prototype = some ctor
  primitive : factory.strings.isRegExp h (text s) = some (.normal false,h)
  getPrototype : newTarget.Read h
  fresh : h.node x.id = none
  object : t.node x.id = some (complete home)
  allocation : h.allocate (complete home) = (x.id,t)
  initialized : RegExpConstructor.Initialized factory (h.allocate (raw home)).2 x.id (text s) f
    (.normal (ready x.id s f),t)
  flags : x.originalFlags = f
  code : Decoded s f x.pattern

theorem created (ok : create s f h = some (x,t)) : Created s f h x t := by
  unfold create at ok
  split at ok
  next good =>
    obtain ⟨both,validF⟩ := Bool.and_eq_true_iff.mp good
    obtain ⟨seen,validS⟩ := Bool.and_eq_true_iff.mp both
    obtain ⟨c,node,more⟩ := Assign.bind_some_iff.mp ok
    split at more
    next extendsCtor =>
      obtain ⟨p,compiled,last⟩ := Assign.bind_some_iff.mp more
      cases last
      refine ⟨⟨c,node,extendsCtor⟩,rfl,Lookup.read seen,h.allocate_fresh (complete home),h.node_allocate (complete home),rfl,?_,
        rfl,decoded compiled⟩
      have allowed : factory.accepts s f = true := by dsimp only [factory];rw [compiled];rfl
      have a := Strings.coerce_iff.mp
        (Strings.MatchCreation.primitive validS factory.strings (h.allocate (raw home)).2)
      have b := Strings.coerce_iff.mp
        (Strings.MatchCreation.primitive validF factory.strings (h.allocate (raw home)).2)
      exact .normal (a := s) a (.normal b
        ⟨allowed,.normal (RegExpConstructor.set_zero h home getter 2) rfl⟩)
    next => cases more
  next => cases ok

end JsProof.Test262.RegExpSubclass
