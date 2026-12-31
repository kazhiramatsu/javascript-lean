import Test262SmTypedEndBinding
import ObjectApplyArguments

/-!
Capture the local values and next methods before any loop bodies. Reflect.apply reads length from a real zero-item literal. It forwards the foreign view unchanged, and the later call uses the local next identity. The two tuple projections select the constructor realm and the owner of the detach operation independently.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedEnd
open Objects
open Values (Number Datum Text)
open GeneratorMeta (flag key num V unpack repack guarded fn hidden ascii)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken numberToken)
open TypedArrayStates (target targetId bufferId)
open TypedArrays (Element Witness)
open TypedArrayIndex (Snapshot)
open FunctionNew (Store deny)
open ByteConversions (Column atIndex)
open SmTypedSeries (cell)
open SmTypedDense (blank)
open SmTypedSet (config live)
open SmTypedShell (Ctor roster)
open SmTypedClone (numeric Each each_iff Accepted Holds record)
open SmTypedAcross (source Fits)
open DataViews (Bytes)
open Objects.Iteration
open TypedArrays.Iter (rows Row Trace)
open TypedIterCore (IterKind)
open TypedIterCore (projected bytes access Next start)
open IteratorIndexed (initial layout)
open SmTypedSeries (view)
open SmTypedClone (ValuesFit)
open SmTypedSet (bytesOf)

open FunctionDispatch.Effects (applyWith Collected collected_iff)
open IteratorIndexed (base)
open SmTypedWalk (functions)

def intrinsic := SmTypedWalk.id .value
def args := (functions .value).nodes.length
def owner := ((functions .value).allocate (Arrays.build (some 0) 0 [])).2

def readArgs : ArraySearch.Ops Unit :=
  ArraySearch.ordinary deny (fun _ _ => none) fun h arg =>
    match arg with
    | .primitive (.number n) => some (.normal (ArraySearch.truncate n),h)
    | _ => none

def enabled (_ : Store) (i : Nat) := ({} : TypedArrayBrands.Store).callable (.object i)

structure Applied : Prop where
  argsLiteral : Arrays.literal (some 0) [] = some (Arrays.build (some 0) 0 [])
  vacant : (functions .value).node args = none
  list : Collected readArgs owner args 0 [] owner
  reflect : ∀ (invoke : FunctionDispatch.Invoke Unit) (receiver : V),
    applyWith .reflect enabled readArgs 0 invoke owner (.object intrinsic) receiver (.object args) =
      invoke owner intrinsic receiver []
  next : ∀ (read : FunctionDispatch.ListFrom Unit) (invoke : FunctionDispatch.Invoke Unit)
      (h : Store) (receiver : V),
    FunctionDispatch.run (fun _ i => decide (i = base.nextId)) read invoke h receiver (.call [])
      (.object base.nextId) = invoke h base.nextId receiver []

theorem applied : Applied :=
  ⟨rfl,rfl,collected_iff.mp rfl,fun _ _ => rfl,fun _ _ _ _ => rfl⟩

def identity := Value.object base.nextId

structure Receiver (c : Ctor) : Prop where
  localView : SmTypedWalk.Surface c .value
  symbol : SmTypedWalk.Alias c
  common : Applied
  capital : SmTypedSet.Built c.element 0
  method : Next cursor.id cursor.active.heap
  afterReference : Next (start TypedIterCore.refState.active.heap .value).id
    (start TypedIterCore.refState.active.heap .value).active.heap
  identityCheck : HarnessSelf.equal identity identity = true
  prototype : TypedIterCore.SameParent .value
  reference : SmTypedWalk.Surface ⟨.uint8,false⟩ .value

theorem receiver (c : Ctor) : Receiver c := by
  have first := SmTypedWalk.surface c .value
  exact ⟨first,first.alias rfl,applied,SmTypedSet.built _ (by decide),
    access _ _ (fun _ _ h => h),get_iff.mpr rfl,(HarnessSelf.same_iff _ _).mpr rfl,
    TypedIterCore.same_parent _,SmTypedWalk.surface _ _⟩

def slots (r : Route) := (realm r.arrayOther,realm r.bufferOther)
def storage (_e : Element) (r : Route) := (slots r).2
def creator (c : Ctor) (r : Route) := ((slots r).1,c.element)
def ownerPair (e : Element) (r : Route) := (storage e r,bufferId)

structure Selected (c : Ctor) (r : Route) : Prop where
  constructor : creator c r = (realm r.arrayOther,c.element)
  acquired : Bound r.fields
  returned : Bound assignment
  buffer : ownerPair c.element r = (realm r.bufferOther,bufferId)
  distinct : (creator c r).1 = storage c.element r ↔ r.arrayOther = r.bufferOther
  localMethod : Receiver c
  peer : TypedArrayIndexRealm.Bound c.element

theorem selected (c : Ctor) (r : Route) : Selected c r := by
  refine ⟨rfl,pair_bound _,destructuring,rfl,?_,receiver _,TypedArrayIndexRealm.bound _⟩
  change realm r.arrayOther = realm r.bufferOther ↔ r.arrayOther = r.bufferOther
  cases r with
  | mk a b => cases a <;> cases b <;> decide

end JsProof.Test262.SmTypedEnd
