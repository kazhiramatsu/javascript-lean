import Test262StringBoundSplit

/-! A second outcome for the *contextual* store is kept separate from
ECMA-262 SetMutableBinding. The ordinary result is still required.
In the diagnostic path the catch clause discards the ReferenceError.
There is no reference to the exception after catch and no local escape. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
set_option maxHeartbeats 2300000
namespace JsProof.Test262.StringBoundSplit
open StringBoundGlobal
open Objects
open Values (Text Datum)
open StringScripts (World State getter proto)
open RegExpIterator (globalId functionPrototype)
open PrimitiveHome (key)
open RegExpMatch (Lookup Resolved resolved)
open BoxedBrand (link)

open StringSplitOrder (Methods)


inductive WriteResult where
  | wrote | referenceError
  deriving DecidableEq

/-- This diagnostic rule is conditional on an inherited data property,
an absent own binding and the V8 strict contextual-store branch. -/
def contextual (strict : Bool) (h : World) : Option WriteResult := do
  let o ← h.node globalId
  if strict && (o.own objectText).isNone then return .referenceError
  return .wrote

def InheritedIn (h : World) :=
  (∃ o, h.node globalId = some o ∧ o.own objectText = none) ∧
    Search h globalId objectText 3 (some inherited)

theorem contextual_result (seen : InheritedIn h) (strict : Bool) :
    contextual strict h = some (if strict then .referenceError else .wrote) := by
  obtain ⟨⟨o,node,missing⟩,_⟩ := seen
  rw [contextual,node]
  change (if strict && (o.own objectText).isNone then some WriteResult.referenceError else some WriteResult.wrote) = _
  rw [missing]
  cases strict <;> rfl

theorem inherited_has_binding (seen : InheritedIn h) :
    Get getter h globalId objectText global 3 (.normal standard,h) := by
  exact ⟨some inherited,seen.2,.data⟩

def cells (j : ObjectId) (n : Nat) : List Text → List Lookup
  | [] => []
  | x :: xs => ⟨j,Assign.indexKey n,text x⟩ :: cells j (n+1) xs

def inspection (p : Program) (j : ObjectId) (xs : List Text) :=
  [binding p.names.tag undefTag,binding p.names.result (.object j),
    ⟨j,Assign.lengthKey,number xs.length⟩] ++ cells j 0 xs ++ eqReads

def endpoints (wrote : Bool) (p : Program) (j : ObjectId) (xs : List Text) (v : World) :=
  let hit := if wrote then installedMethod else inherited
  decide (search v globalId objectText 3 = some (some hit)) &&
  RegExpMatch.resolve v (inspection p j xs)

def Endpoints (wrote : Bool) (p : Program) (j : ObjectId) (xs : List Text) (v : World) :=
  Search v globalId objectText 3 (some (if wrote then installedMethod else inherited)) ∧
    Resolved v (inspection p j xs)

theorem endpoints_ok (hit : endpoints wrote p j xs v = true) : Endpoints wrote p j xs v := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp hit
  exact ⟨search_iff.mpr (of_decide_eq_true a),resolved b⟩

theorem distinguished (yes : Endpoints true p j xs v) (no : Endpoints false p j₂ ys w) : v ≠ w := by
  intro same
  cases same
  have a := yes.1.run
  have b := no.1.run
  rw [a] at b
  cases b

def finish (wrote : Bool) (p : Program) (xs : List Text) (i : ObjectId) (l : Objects.Value) (ms : Methods)
    (w : World) : Option World := do
  let a ← bare w p.names.tag
  let f : Frame := ⟨i,l,ms,a⟩
  let q ← arguments p f
  let (.normal (.object j),u) ← invoke f q | none
  let v ← place u (key p.names.result) (.object j)
  guard (observe v p j)
  guard (endpoints wrote p j xs v)
  return v

def Finished (wrote : Bool) (p : Program) (xs : List Text) (i : ObjectId) (l : Objects.Value) (ms : Methods)
    (w v : World) :=
  ∃ a q j u,
    Bare w p.names.tag a ∧ EvaluatedArguments p ⟨i,l,ms,a⟩ q ∧
    Invoked ⟨i,l,ms,a⟩ q j u ∧
    (∀ strict, Placed strict u (key p.names.result) (.object j) v) ∧ Observed v p j ∧
    Endpoints wrote p j xs v

theorem finished (ok : finish wrote p xs i l ms w = some v) : Finished wrote p xs i l ms w v := by
  obtain ⟨a,tag,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨q,args,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨out,call,rest⟩ := Assign.bind_some_iff.mp rest
  split at rest
  next j u =>
    obtain ⟨r,store,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,read,rest⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨_,post,done⟩ := Assign.bind_some_iff.mp rest
    cases done
    exact ⟨a,q,j,u,bare_ok tag,arguments_ok args,invoked call,fun strict => placed store strict,
      observed (GeneratorMeta.guarded read),endpoints_ok (GeneratorMeta.guarded post)⟩
  next => cases rest

end JsProof.Test262.StringBoundSplit
