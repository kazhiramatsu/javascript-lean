import JModelProxyQuery
import JModelProxyMutationStages

/-! The VM installs the argument array only after selecting a trap.
Its cells are fresh data properties, the length is writable and
all previously allocated objects remain at their original sites. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ProxyCaller
open Objects (Heap ObjectId Key Outcome)
open Objects.Proxies.Forward (Machine Arguments listSite arguments)
open Objects.BoundForward (Call Build)
open Flow (Runs)
open Flow.Linear (machine effect runs_iff sequence effect_of_implements)
open Flow.Effect (Implements)
open Flow.ObjectEffect (next chain lift atomic)
open ProxyTransit (V Code named Select Selects Caller through through_iff Traps)
open ProxyCommit (Stage stage EndpointAt)
variable {S A : Type} {h u t : Heap S} {i f owner target nt : ObjectId}
  {args : List V} {self : V} {m : Machine S} {sel : Select S}

def produce (proto : ObjectId) (args : List V) (k : ObjectId → Code S A) : Code S A :=
  if args.length ≤ Objects.Arrays.maxLength then .read fun h =>
    let (i,t) := listSite h proto args
    .write t (k i)
  else .blocked "argument list too long"

theorem produced {proto : ObjectId} {k : ObjectId → Code S A} {out : Objects.Completion A} :
    Runs machine (produce proto args k) h out t ↔
      args.length ≤ Objects.Arrays.maxLength ∧ ∃ i u, listSite h proto args = (i,u) ∧
        Arguments h proto args i u ∧ Runs machine (k i) u out t := by
  rw [produce]
  by_cases small : args.length ≤ Objects.Arrays.maxLength
  · rw [ite_eq_left small,Runs.read_iff,Runs.write_iff]
    constructor
    · intro run
      exact ⟨small,_,_,rfl,arguments h proto args small,run⟩
    · rintro ⟨_,i,u,eq,_,run⟩
      rw [eq]
      exact run
  · rw [ite_eq_right small]
    exact ⟨fun bad => (by cases bad),fun bad => (small bad.1).elim⟩

def handle (body : Call S) : Caller S := fun i self args =>
  lift (fun h => body h i self args)

def Performs (body : Caller S) (op : Call S) :=
  ∀ i self args, Implements machine (body i self args) (fun h => op h i self args)

theorem handles (op : Call S) : Performs (handle op) op :=
  fun _ _ _ => atomic _

def object : V → Code S ObjectId
  | .object i => .done (.normal i)
  | _ => .done .typeError

theorem object_iff (v) : Implements machine (object (S:=S) v)
    (Objects.Proxies.Forward.objectResult v) := by
  cases v <;> exact Implements.done _

theorem constructed {p : Code S V} :
    Runs machine (next p object) h (.normal i) t ↔
      Runs machine p h (.normal (.object i)) t := by
  rw [next,Runs.bind_iff]
  constructor
  · rintro ⟨out,u,called,done⟩
    cases out with
    | normal v => cases v <;> cases done; exact called
    | _ => cases done
  · exact fun hit => ⟨_,_,hit,.done⟩

theorem not_object {p : Code S V} {v}
    (ran : Runs machine p h (.normal v) t)
    (primitive : ∀ i, v ≠ .object i) :
    Runs machine (next p object) h .typeError t := by
  refine Runs.bind_iff.mpr ⟨_,_,ran,?_⟩
  cases v with
  | object j => exact (primitive j rfl).elim
  | _ => exact .done

end JsProof.JSCert.Registered.ProxyCaller
