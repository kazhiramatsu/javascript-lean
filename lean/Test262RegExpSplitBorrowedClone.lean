import Test262RegExpSplitBorrowedConvert

/-! RegExp construction with an unbranded object pattern. Check
@@match before [[OriginalSource]], then allocate the pending RegExp
before running the user conversion. Preserve sticky clone identity. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpSplitBorrowed
open Objects
open Values (Text Number)
open TypedArrayBrands (Tokens Reader)
open StringScripts (World State proto)
open RegExpExec (lastKey)
open RegExpMatch (Lookup Resolved resolve resolved)
open PrimitiveHome (key)
open RegExpIterator (globalId functionPrototype)
open RegExpTemplate (text)
open RegExpTextSeparator (Source make Created created)
open RegExpContext (Literal)
open RegExpMatchAll (Matcher)
open RegExpLiveCursor (cast_text)
open RegExpActions (Prototype prototype prototype_read)
open RegExpProtocol (Kind)
open RegExpReplaceCompile (fnObject)
open RegExpLiveCursor (place Placed placed safe simple)
open StringScripts (matchKey)
open RegExpGroupView (checkArray ComparedTo compared)
open StringMatchIterator (ctor)
open RegExpSplitRealm (initial loan)
open RegExpConstructor (protoKey raw)

def attempt (x : Site) (h : World) (c i : ObjectId) (f : Text) :
    Option (Outcome State Matcher) := do
  if c = ctor ∧ i = x.id then
    let op := intrinsic x
    if search h x.id matchKey 3 = some none then
      let (.normal v,t) ← Objects.get op.getter h op.ctor protoKey (.object op.ctor) op.fuel
        | none
      let (j,u) := t.allocate (raw op.proto)
      if v = .object op.proto ∧ converts x u = true ∧ Strings.allowed f = true then
        RegExpConstructor.write op j x.p.separator f u
      else none
    else none
  else none

structure Built (x : Site) (h : World) (f : Text) (m : Matcher) (t : World) : Prop where
  semantics : RegExpConstructor.Built (intrinsic x) h x.id f (.normal m,t)
  missing : Search h x.id matchKey 3 none
  ordinary : (intrinsic x).strings.isRegExp h (.object x.id) = some (.normal false,h)
  order : ∃ w j u,
    Get (intrinsic x).getter h ctor protoKey (.object ctor) 3
      (.normal (.object StringFlags.prototype),w) ∧
    w.allocate (raw StringFlags.prototype) = (j,u) ∧
    Converted x u ∧ RegExpConstructor.Written (intrinsic x) j x.p.separator f u (.normal m,t)

theorem built (ok : attempt x h c i f = some (.normal m,t)) :
    c = ctor ∧ i = x.id ∧ Built x h f m t := by
  unfold attempt at ok
  split at ok
  case isFalse => cases ok
  rename_i target
  split at ok
  case isFalse => cases ok
  rename_i absent
  obtain ⟨_,hit,ok⟩ := Assign.bind_some_iff.mp ok
  split at ok
  next v w =>
    dsimp only at ok
    split at ok
    next checked =>
      obtain ⟨rfl,checked,small⟩ := checked
      have missing : RegExpFlags.Accessed (StringFlags.getter {}) StringFlags.accessor 3
          h x.id matchKey (.normal .undef,h) :=
        ⟨none,search_iff.mpr absent,Objects.read_iff.mpr rfl⟩
      have ordinary : (intrinsic x).strings.isRegExp h (.object x.id) = some (.normal false,h) :=
        StringFlags.match_slot missing
      have cast := converted checked
      have wrote := RegExpConstructor.write_iff.mp ok
      have read := get_iff.mpr hit
      have selected : RegExpConstructor.Selected (intrinsic x) x.id false h (.normal (.object x.id),h) :=
        rfl
      refine ⟨target.1,target.2,?_,search_iff.mpr absent,ordinary,_,_,_,read,rfl,cast,wrote⟩
      exact .normal ordinary (.normal selected (.normal read
        ⟨rfl,w.allocate_fresh (raw StringFlags.prototype),w.node_allocate _,
          .normal cast.cast (.normal (cast_text (Strings.allowed_iff.mp small)) wrote)⟩))
    next => cases ok
  next => cases ok

def ops (x : Site) : RegExpSplit.Ops State :=
  {RegExpTextSeparator.ops {} x.p.source x.literal with realm.construct := attempt x}

end JsProof.Test262.RegExpSplitBorrowed
