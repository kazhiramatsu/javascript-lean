import Test262RegExpSplitDeletedReject

/-! Losing the flags getter means the inherited lookup falls through.
The observable flags are ToString(undefined), with the sticky suffix
added only after the search. Constructor failure prevents collection. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 2600000
namespace JsProof.Test262.RegExpSplitDeleted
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
open RegExpTextSeparator (splitId request)
open Strings.Protocol (Input getV Executed)

def ops (r : StringFlags.Scope) (x : Source) (p : Literal) : RegExpSplit.Ops State :=
  {RegExpTextSeparator.ops r x p with realm.construct := build r x}

def call (r : StringFlags.Scope) (x : Source) (p : Literal) (h : World)
    (f self : Objects.Value) (args : List Objects.Value) : Option (Outcome State Objects.Value) := do
  if f = .object splitId then
    let [v,lim] := args | none
    RegExpSplit.run (ops r x p) h self v lim
  else none

def library (r : StringFlags.Scope) (x : Source) (p : Literal) :
    Strings.Protocol.Ops State :=
  {RegExpTextSeparator.library r x p with strings.conversion.call := call r x p}

def missing := Assignments.ascii "undefined"
def invalid := RegExpSplit.sticky missing

theorem appended : invalid = Assignments.ascii "undefinedy" := rfl

def invoke (r : StringFlags.Realm) (x : Source) (p : Literal) (i : ObjectId) (s : Text) :
    Option (ObjectId × World) := do
  let lib := library r.scope x p
  let a := ops r.scope x p
  let (.normal fn,h) ← getV lib r.heap (request (text s) i .undef) | none
  if fn = .object splitId then
    let (.normal c,w) ← SpeciesConstructor.run a.realm.species h i | none
    if search w i slot a.realm.species.fuel = some none then
      attempt r.scope x w c i invalid
    else none
  else none

structure Threw (r : StringFlags.Realm) (x : Source) (p : Literal) (i : ObjectId) (s : Text)
    (j : ObjectId) (t : World) : Prop where
  semantics : Executed .es2025 (library r.scope x p) (request (text s) i .undef) r.heap
    (.throwValue (.object j),t)
  delegated : ∃ h c w, getV (library r.scope x p) r.heap (request (text s) i .undef) =
    some (.normal (.object splitId),h) ∧
    RegExpSplit.Applied (ops r.scope x p) h (.object i) (text s) .undef
      (.throwValue (.object j),t) ∧
    SpeciesConstructor.Selected (ops r.scope x p).realm.species h i (.normal c,w) ∧
    Search w i slot (ops r.scope x p).realm.species.fuel none ∧
    Rejected r.scope x w c i invalid j t

theorem threw (valid : Strings.allowed s = true) (hit : invoke r x p i s = some (j,t)) :
    Threw r x p i s j t := by
  unfold invoke at hit
  obtain ⟨_,found,hit⟩ := Assign.bind_some_iff.mp hit
  split at hit
  next fn h =>
    split at hit
    next right =>
      subst fn
      obtain ⟨_,chosen,hit⟩ := Assign.bind_some_iff.mp hit
      split at hit
      next c w =>
        split at hit
        next absent =>
          let a := ops r.scope x p
          obtain ⟨bad,ended⟩ := rejected hit
          have read : RegExpFlags.Accessed a.realm.species.getter a.realm.flagsGetter
              a.realm.species.fuel w i slot (.normal .undef,w) :=
            ⟨none,search_iff.mpr absent,Objects.read_iff.mpr rfl⟩
          have failed : RegExpSplit.Applied a h (.object i) (text s) .undef
              (.throwValue (.object j),t) :=
            Outcome.Follows.normal (cast_text (Strings.allowed_iff.mp valid))
              (.normal (SpeciesConstructor.run_iff.mp chosen)
                (RegExpSplit.failed_constructor (ops := a) (f := missing) read rfl ended s .undef))
          have delivered : call r.scope x p h (.object splitId) (.object i) [text s,.undef] =
              some (.throwValue (.object j),t) := by
            rw [call,ite_eq_left rfl]
            exact RegExpSplit.run_iff.mpr failed
          refine ⟨?_,h,c,w,found,failed,SpeciesConstructor.run_iff.mp chosen,
            search_iff.mpr absent,bad⟩
          exact Strings.Protocol.Then.normal found
            (.called (out := (.throwValue (.object j),t)) rfl (decide_eq_true rfl) delivered)
        next => cases hit
      next => cases hit
    next => cases hit
  next => cases hit

end JsProof.Test262.RegExpSplitDeleted
