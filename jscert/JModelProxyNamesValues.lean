import JModelProxyMutationEffects
import ObjectProxyNames

/-! CreateListFromArrayLike keeps the conversion heap and performs
a checked Get at each successive index. Rejected keys and exceptions
skip all remaining reads, including conversion of the final list. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ProxyListing
open Objects (Heap ObjectId Key Outcome Descriptor)
open Objects.Assign (indexKey lengthKey)
open Objects.Proxies (honorsKeys)
open Objects.Proxies.Presence (keyValue)
open Objects.Proxies.Forward.Names (API)
open Flow (Runs)
open Flow.Linear (machine effect runs_iff sequence effect_of_implements)
open Flow.Effect (Implements)
open Flow.ObjectEffect (next chain lift atomic)
open ProxyTransit (V Code named)
open ProxyCommit (Stage stage EndpointAt)
variable {S : Type} {h u t : Heap S} {k : Key} {ks xs ys : List Key}
  {id target owner f : ObjectId} {api : API S}
open Objects.FunctionDispatch.Effects (walk)
open Objects.ArraySearch (Ops toLength)
open Objects.Proxies.KeyList (checked key)

def rows (ops : Ops S) (i k : Nat) : Nat → Nat → Code S (List V)
  | 0,_ => .done (.normal [])
  | _+1,0 => .blocked "key list budget"
  | n+1,fuel+1 =>
    next (lift (fun h => ops.get h i (indexKey k))) fun v =>
      (rows ops i (k+1) n fuel).bind fun answer => .read fun h =>
        let out := Outcome.map (v :: ·) (answer,h)
        .write out.2 (.done out.1)

theorem rows_iff (ops : Ops S) (i k n fuel : Nat) :
    Implements machine (rows ops i k n fuel) (fun h => walk ops i h k n fuel) := by
  induction n generalizing k fuel with
  | zero => exact Implements.done _
  | succ n ih =>
    cases fuel with
    | zero => exact Implements.blocked _
    | succ fuel =>
      exact chain (atomic (fun h => ops.get h i (indexKey k)))
        (fun v => Flow.ObjectEffect.map (ih (k+1) fuel) (Outcome.map (v :: ·)))

def supplied (ops : Ops S) (i budget : Nat) : Code S (List V) :=
  next (next (lift (fun h => ops.get h i lengthKey))
    (fun x => lift (fun h => ops.convert h x))) fun len =>
      rows ops i 0 (toLength len) budget

theorem supplied_iff (ops : Ops S) (i budget) :
    Implements machine (supplied ops i budget)
      (fun h => Objects.FunctionDispatch.Effects.provide ops budget h i) :=
  chain (chain (atomic (fun h => ops.get h i lengthKey))
    (fun x => atomic (fun h => ops.convert h x)))
    (fun len => rows_iff ops i 0 (toLength len) budget)

def read (ops : Ops S) (budget i : Nat) : Code S (List Key) :=
  next (supplied (checked ops) i budget) fun xs =>
    Flow.Linear.fetch (xs.mapM key) (fun ks => .done (.normal ks))

theorem read_iff (ops : Ops S) (budget i) :
    Implements machine (read ops budget i)
      (fun h => Objects.Proxies.KeyList.read ops budget h i) := by
  unfold read
  refine chain (supplied_iff (checked ops) i budget)
    (g := fun (xs : List V) h => do let ks ← xs.mapM key; return (.normal ks,h)) ?_
  intro xs
  cases xs.mapM key with
  | none => exact Implements.blocked _
  | some => exact Implements.done _

end JsProof.JSCert.Registered.ProxyListing
