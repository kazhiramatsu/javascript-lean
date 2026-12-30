import Test262RegExpInventory

/-! A closed native realm with callable flag accessors. Fresh words
of plain alphanumeric characters and a primitive RegExp(pattern,flags)
call take the same receiver allocation and zero initialization path.
No matcher execution or source rendering is inferred from the flags. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.RegExpFlagViews
open Objects
open Values (Text Datum)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpFlags (Flag)
open RegExpInventory (Target extract Extracted extracted)
open StringFlags (prototype reading)
open RegExpMatch (Lookup resolve Resolved resolved)
open RegExpIterator (globalId functionPrototype callId)
open PrimitiveHome (key)
open RegExpModifier (Source canEnter)
open RegExpConstructor (Converted raw zero)

def proxyCtor := RegExpSource.initial.heap.nodes.length

def initial : StringFlags.Realm :=
  let h := RegExpSource.initial.heap
  let names := (h.node globalId).getD {}
  let t := h.setNode globalId (names.put (key "Proxy") (BoxedBrand.link proxyCtor))
  let f := proto functionPrototype []
  let u := (StringFlags.accessor :: RegExpFlags.order.map reading).foldl
    (fun w i => w.setNode i f) t
  ⟨(u.allocate f).2,{}⟩

def callVia (x : Target) : Lookup := ⟨x.getter,key "call",.object callId⟩
def proxyName : Lookup := ⟨globalId,key "Proxy",.object proxyCtor⟩
def typeError : Lookup := ⟨globalId,key "TypeError",.object RegExpSource.typeError⟩

theorem installed (f : Flag) :
    (callVia (.field f)).Read initial.heap ∧ (callVia .flags).Read initial.heap ∧
    proxyName.Read initial.heap ∧ typeError.Read initial.heap := by
  refine ⟨?_,Lookup.read rfl,Lookup.read rfl,Lookup.read rfl⟩
  cases f <;> exact Lookup.read rfl

def admits (s : Source) :=
  (s.construct || !s.x.pattern.isEmpty) &&
  s.x.pattern.all (fun n => RegExpLiveCursor.simple [n]) &&
  StringFlags.legal s.x.code && !(s.x.code.contains 117 && s.x.code.contains 118)

def create (r : StringFlags.Realm) (s : Source) :=
  if canEnter r.heap s && admits s then some (StringFlags.create r s.x.code) else none

structure Created (r : StringFlags.Realm) (s : Source) (i : ObjectId)
    (u : StringFlags.Realm) : Prop where
  grammar : admits s = true
  legal : RegexpFlagAccess.Admissible s.x.code
  direct : s.construct = true → RegExpModifier.ctorName.Read r.heap ∧
    StringFlags.isRegExp r.scope r.heap s.x.value = some (.normal false,r.heap)
  prototype : RegExpModifier.proto.Read r.heap
  init : ∃ h, r.heap.allocate (raw StringFlags.prototype) = (i,h) ∧
    Converted (RegExpMatch.nativeOps r.scope 0 none) h s.x.value (.normal s.x.pattern,h) ∧
    Converted (RegExpMatch.nativeOps r.scope 0 none) h s.x.options (.normal s.x.code,h) ∧
    Objects.Set StringScripts.getter h i RegExpExec.lastKey zero (.object i) 3 (.normal true,u.heap)
  fresh : r.heap.node i = none
  own : u.heap.node i = some StringFlags.literal
  flags : StringFlags.original u.scope i = some s.x.code
  frame : ∀ j o, r.heap.node j = some o → u.heap.node j = some o

theorem created (ok : create r s = some (i,u)) : Created r s i u := by
  unfold create at ok
  split at ok
  next good =>
    obtain ⟨path,legal⟩ := Bool.and_eq_true_iff.mp good
    obtain ⟨names,size⟩ := Bool.and_eq_true_iff.mp path
    obtain ⟨ctor,base⟩ := Bool.and_eq_true_iff.mp names
    obtain ⟨pattern,flags⟩ := Bool.and_eq_true_iff.mp size
    cases ok
    let t := (r.heap.allocate (raw StringFlags.prototype)).2
    have alloc := StringFlags.fresh r s.x.code
    refine ⟨legal,?_,?_,Lookup.read base,⟨t,rfl,?_,?_,
      RegExpConstructor.set_zero r.heap _ StringScripts.getter 2⟩,alloc.1,alloc.2.1,
      alloc.2.2.1,fun j o old => Heap.allocate_preserves old _⟩
    · obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp legal
      exact ⟨RegexpFlagAccess.unique_iff.mp (Bool.and_eq_true_iff.mp a).2,(Bool.not_eq_true' _).mp b⟩
    · intro call
      rw [call] at ctor
      exact ⟨Lookup.read ctor,rfl⟩
    · exact RegExpConstructor.convert_iff.mp (Strings.MatchCreation.primitive pattern _ t)
    · generalize s.x = x at flags ⊢
      obtain ⟨_,f⟩ := x
      cases f with
      | none => exact RegExpConstructor.convert_iff.mp rfl
      | some => exact RegExpConstructor.convert_iff.mp (Strings.MatchCreation.primitive flags _ t)
  next => cases ok

end JsProof.Test262.RegExpFlagViews
