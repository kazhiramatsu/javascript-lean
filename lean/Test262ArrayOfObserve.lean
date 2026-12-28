import Test262ArrayOfProxy

/-!
Separate ordinary reads, instanceof through the prototype chain and
the harness's destructive property probe. Every abrupt response must
carry the right origin as well as the expected error kind.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayOf
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open KeyedTable.Read (take word text datum number Reader)
open IteratorBuild.Read (small expected equal instanceOf)
open IteratorCopy.Read (endAssertion endObject define)
open Assign (lengthKey indexKey)
open ArrayOf (Site Ops End)
open Assignment.Closing (Hooks)
open IteratorBuild (plain customInstance constructor inherited)
open IteratorBuild.Id (root arrayProto customProto objectCtor arrayCtor ctor)
open Compound.ArithmeticNumber (sum)


def ops (b : Builder) : Ops State where
  isConstructor := isConstructor
  construct := construct b
  create h n := ArrayFrom.arrayTarget arrayProto h (some n)
  define :=
    if b.isArray then ArrayFrom.arrayDefine
    else if b = .throwIndex then proxyDefine else ArrayFrom.ordinaryDefine
  finish :=
    if b.isArray then ArrayFrom.arrayLength
    else if b = .throwIndex then fun _ _ _ => none else ArrayFrom.ordinaryLength hooks

def instanceOf (h : Memory) (i c : ObjectId) : Option Unit := do
  let .object proto ← Indexed.read h c (key "prototype") | none
  guard (← Lineage.contains h i proto)

def read (h : Memory) (i : ObjectId) (k : Key) (v : V) : Bool :=
  decide (Indexed.read h i k = some v)

def observed (h : Memory) (b : Builder) (i : ObjectId) : Observation → Bool
  | .instance => (instanceOf h i b.instanceCtor).isSome
  | .length v => read h i lengthKey (.primitive v)
  | .index k v => read h i (indexKey k) (.primitive v)
  | .hits n => decide (Datum.number h.extra.hits = n)
  | .argument v => decide (h.extra.observed = .primitive v)
  | .receiver => decide (h.extra.receiver = .object i)

def accepted (h : Memory) (b : Builder) (i : ObjectId) : Expected → Option Memory
  | .values claims => do
    guard (claims.all (observed h b i))
    return h
  | .descriptor n => CopyScripts.verify h i [48] (ArrayFrom.index n) (IteratorBuild.trial n)
  | .throws _ => none

def origin : Builder → Option Site
  | .throwStart => some .construct
  | .throwLength => some .length
  | .throwIndex => some (.index 0)
  | _ => none

def responds (b : Builder) (what : Expected) (endpt : End State) : Option Memory := do
  let ⟨site,status,h⟩ := endpt
  guard (!h.extra.bad)
  match status with
  | .normal (.object i) =>
    guard (decide (site = .complete) && h.extra.raised.isNone)
    accepted h b i what
  | .typeError =>
    let .throws .typeError := what | none
    guard (decide ((b = .sealed ∨ b = .fixed) ∧ site = .index 0 ∧ h.extra.raised = none))
    return h
  | .throwValue (.object e) =>
    let .throws .testError := what | none
    guard (decide (origin b = some site ∧ h.extra.raised = some (site,e) ∧
      h.node e = some {prototype:=some errorProto}))
    return h
  | _ => none

variable {h z : Memory} {i j : ObjectId} {v : V} {k : Key} {b : Builder}

theorem checked_instance (ok : instanceOf h i j = some ()) :
    ∃ proto, (∀ call, Get call h j (key "prototype") (.object j)
      h.nodes.length (.normal (.object proto),h)) ∧ Objects.Reach h i proto := by
  obtain ⟨value,get,rest⟩ := unpack ok
  cases value with
  | object proto =>
    obtain ⟨hit,contains,passed⟩ := unpack rest
    exact ⟨proto,Indexed.get_data get,(Lineage.contains_iff contains).mp (guarded passed)⟩
  | _ => cases rest

theorem checked_read (ok : read h i k v = true) (call : Calls State) :
    Get call h i k (.object i) h.nodes.length (.normal v,h) :=
  Indexed.get_data (of_decide_eq_true ok) call

theorem all_observed {claims} (ok : accepted h b i (.values claims) = some z) :
    z = h ∧ ∀ q ∈ claims, observed h b i q = true := by
  obtain ⟨_,hit,done⟩ := unpack ok
  cases done
  have holds : claims.all (observed h b i) = true := guarded hit
  exact ⟨rfl,(Values.checked_all _ _).mp holds⟩

theorem checked_index {n}
    (ok : accepted h b i (.descriptor n) = some z) (call : Calls State) :
    CopyScripts.Probed call h i (indexKey 0) (ArrayFrom.index n) (IteratorBuild.trial n) z ∧
    ∃ o, z.node i = some o ∧ o.own (indexKey 0) = none := by
  obtain ⟨_,_,_,o,_,after,gone,_⟩ := CopyScripts.verify_frame
    (show CopyScripts.verify h i [48] (ArrayFrom.index n) (IteratorBuild.trial n) = some z from ok)
  exact ⟨CopyScripts.verify_sound call (name:=[48]) ok,o,after,gone⟩
end JsProof.Test262.ArrayOf
