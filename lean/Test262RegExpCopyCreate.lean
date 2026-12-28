import ObjectRegExpDispatchLaws
import Test262RegExpModifier

/-! A fresh original supplies [[OriginalSource]] and [[OriginalFlags]].
The copy may override the flags without reading a public property.
The ordinary inherited @@match read precedes both slot selection and
allocation of the distinct second receiver. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpCopy
open Objects
open Values (Text)
open RegExpModifier (Source ctorName Entered createRx entered)
open RegExpContext (Literal)
open StringFlags (Realm Scope original prototype matcher)
open StringScripts (State World matchKey)

structure Request where
  origin : Source
  overrideFlags : Option Text
  deriving Repr, DecidableEq, Lean.ToExpr

def Request.code (x : Request) := x.overrideFlags.getD x.origin.x.code
def Request.flags (x : Request) : Objects.Value :=
  match x.overrideFlags with
  | none => .undef
  | some f => RegExpDispatch.text f

def Request.copy (x : Request) : Source := ⟨⟨x.origin.x.pattern,some x.code⟩,false⟩

def operations (scope : Scope) (j : ObjectId) (s : Text) : RegExpConstructor.Ops State :=
  {RegExpMatch.nativeOps scope 0 none with original := fun i => if i = j then some s else none}

def matchDescriptor : Found :=
  ⟨prototype, .data (.object matcher) true false true⟩

def native (h : World) (i : ObjectId) :=
  decide (search h i matchKey 3 = some (some matchDescriptor))

theorem identified (hit : native h i = true) (scope : Scope) :
    StringFlags.isRegExp scope h (.object i) = some (.normal true,h) := by
  have read : RegExpFlags.Accessed (StringFlags.getter scope) StringFlags.accessor 3
      h i matchKey (.normal (.object matcher),h) :=
    ⟨_,search_iff.mpr (of_decide_eq_true hit),read_iff.mpr rfl⟩
  exact StringFlags.match_value read (by intro bad;cases bad)

def Selected (x : Request) (r : Realm) (i : ObjectId) :=
  RegExpDispatch.Ran (operations r.scope i x.origin.x.pattern) (original r.scope)
    .construct r.heap i x.flags
    (.normal (.prepare x.copy.x.value x.copy.x.options),r.heap)

theorem selected {r : Realm} {x : Request} (brand : original r.scope i = some x.origin.x.code)
    (ok : native r.heap i = true) : Selected x r i := by
  let ops := operations r.scope i x.origin.x.pattern
  have read : ops.strings.isRegExp r.heap (.object i) = some (.normal true,r.heap) :=
    identified ok r.scope
  have src : ops.original i = some x.origin.x.pattern := by
    change (if i = i then some x.origin.x.pattern else none) = _
    rw [ite_eq_left rfl]
  cases x with
  | mk origin flags =>
    cases flags with
    | none => exact RegExpDispatch.clone read src brand
    | some f =>
      exact RegExpDispatch.override read src
        (show RegExpDispatch.text f ≠ Objects.Value.undef by intro eq;cases eq)
        (original r.scope) .construct

structure Pair where
  first : Literal
  i : ObjectId
  intermediate : Realm
  second : Literal
  j : ObjectId
  final : Realm

def copied (r : Realm) (x : Request) : Option Pair :=
  if ctorName.check r.heap then do
    let (p,i,t) ← createRx r x.origin
    if ctorName.check t.heap && native t.heap i then
      let (q,j,u) ← createRx t x.copy
      return ⟨p,i,t,q,j,u⟩
    else none
  else none

structure Cloned (r : Realm) (x : Request) (a : Pair) : Prop where
  resolve : ctorName.Read r.heap
  source : Entered r x.origin a.first a.i a.intermediate
  afterName : ctorName.Read a.intermediate.heap
  selected : Selected x a.intermediate a.i
  target : Entered a.intermediate x.copy a.second a.j a.final
  apart : a.i ≠ a.j
  earlier : a.final.heap.node a.i = some StringFlags.literal
  originalFlags : original a.final.scope a.i = some x.origin.x.code

theorem code (src : Entered r s p i t) : original t.scope i = some s.x.code := by
  obtain ⟨_,_,_,_,_,spec,_⟩ := src.initialized
  rw [← spec.flags]
  exact src.flags

theorem previous (ok : createRx r s = some (p,j,u)) (ne : i ≠ j) :
    original u.scope i = original r.scope i := by
  unfold createRx at ok
  split at ok
  · obtain ⟨_,_,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    let k := r.heap.nodes.length
    have apart : (k == i) = false := by
      cases eq : k == i with
      | false => rfl
      | true => exact False.elim (ne (Nat.eq_of_beq_eq_true eq).symm)
    change ((List.find? (fun v => v.1 == i)
      ((k,s.x.code) :: r.scope.slots)).map Prod.snd) = _
    rw [List.find?_cons]
    dsimp only
    rw [apart]
    rfl
  · cases ok

theorem cloned (ok : copied r x = some a) : Cloned r x a := by
  unfold copied at ok
  split at ok
  next resolve =>
    obtain ⟨⟨p,i,t⟩,first,rest⟩ := Assign.bind_some_iff.mp ok
    dsimp only at rest
    split at rest
    next known =>
      obtain ⟨⟨q,j,u⟩,second,done⟩ := Assign.bind_some_iff.mp rest
      cases done
      obtain ⟨later,mark⟩ := Bool.and_eq_true_iff.mp known
      have src := entered first
      have dst := entered second
      have apart : i ≠ j := by
        intro same
        subst j
        cases src.receiver.symm.trans dst.fresh
      exact ⟨RegExpMatch.Lookup.read resolve,src,RegExpMatch.Lookup.read later,
        selected (code src) mark,dst,apart,
        dst.frame _ _ src.receiver,(previous second apart).trans (code src)⟩
    next => cases rest
  next => cases ok

end JsProof.Test262.RegExpCopy
