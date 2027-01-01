import FlowClassWithAccess

/-! Only a successful HasProperty reaches the unscopables map. Reads and
    writes use fresh probes on the saved owner without resolving it again. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.ProxyWith.ScopeFlow
open Objects
open GeneratorMeta (V Store key flag num)
open Flow.Linear (effect sequence fetch insist machine emit isolate)
open Flow.Linear.Commands (receipt)

def probeAt (stage : Stage) (i : ObjectId) (x : String) : Built (probe stage i x) :=
  (record (.lookup stage i x)).follow fun _ => has i x

def isBlocked (x : String) (v : V) : Built (blocked x v) := by
  cases v with
  | object i =>
    apply (access i (key x)).follow
    intro a
    exact result (Objects.Properties.truthy a)
  | _ => exact result false

def maskAllows (i : ObjectId) (x : String) : Built (checkMask i x) := by
  apply (access i unscopables).follow
  intro v
  apply (isBlocked x v).follow
  intro b
  exact result (!b)

def binding (i : ObjectId) (x : String) : Built (hasBinding i x) := by
  apply (probeAt .resolve i x).follow
  intro hit
  cases hit with
  | false => exact result false
  | true => exact maskAllows i x

def resolveAt (x : String) : (scope : Scope) → Built (resolve x scope)
  | [] => result (Reference.mk x none)
  | i::scope => by
    apply (binding i x).follow
    intro hit
    cases hit with
    | true => exact result (Reference.mk x (some i))
    | false => exact resolveAt x scope

def readAt (i : ObjectId) (x : String) (strict : Bool) : Built (readBinding i x strict) := by
  apply (probeAt .read i x).follow
  intro hit
  cases hit with
  | true => exact access i (key x)
  | false =>
    cases strict with
    | true => exact fault .bindingGone
    | false => exact result Objects.Value.undef

def writeAt (i : ObjectId) (x : String) (v : V) (strict : Bool) :
    Built (writeBinding i x v strict) := by
  apply (probeAt .write i x).follow
  intro hit
  cases !hit && strict with
  | true =>
    apply (fault (A := Unit) .bindingGone).follow
    intro u
    exact result u
  | false => exact store i x v

def loadRef (strict : Bool) (r : Reference) : Built (RefRead strict r) := by
  unfold RefRead
  cases r.owner with
  | none => exact inspectAt fun s => s.global r.name
  | some i => exact readAt i r.name strict

def storeRef (strict : Bool) (r : Reference) (v : V) : Built (RefWrite strict r v) := by
  unfold RefWrite
  cases r.owner with
  | none => exact assignment r.name v
  | some i => exact writeAt i r.name v strict

def identifier (scope : Scope) (strict : Bool) (x : String) : Built (readName scope strict x) :=
  (resolveAt x scope).follow (loadRef strict)

end JsProof.Test262.ProxyWith.ScopeFlow
