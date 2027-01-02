import JModelProxyDelegateAncestry
import JModelProxyDelegateDense

/-! Array results are indexed and branded. Plain and bound
construction read their own fields. In the registered evaluator
the marker lookup is reached only by the array branch. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ProxyDelegated
open Objects (Heap ObjectId Key Outcome)
open Objects.Assign (indexKey lengthKey)
open Objects.Proxies.Forward (Arguments listSite)
open Objects.BoundForward (Call)
open Flow (Runs)
open Flow.Linear (machine effect sequence runs_iff)
open ProxyTransit (V named)
open ProxyCaller (get)
open ProxyCommit (Stage stage)
open Test262.ProxyForward (inert callId targetId contextId arrayProto links outerId otherId)
open Test262.GeneratorMeta (num key unpack repack guarded)
open Test262.ProxyDelegate
variable {h u t : Memory} {i j : ObjectId} {v : V}
  {body : Call State} {self : V} {args : List V}
variable {xs : List V} {kind : Creator} {count : Nat}

def Field (kind : Creator) (h : Memory) (id : ObjectId) (xs : List V) :=
  ∃ v, Runs machine (get id (key kind.slot)) h v h ∧ xs = [v]

def First (kind : Creator) (h : Memory) (id count : Nat) (xs : List V) :=
  match kind with
  | .array => h.extra.arrays.contains id = true ∧ Dense h id count xs
  | _ => Ancestor h kind.unbound id ∧ Field kind h id xs

def Second (kind : Creator) (h : Memory) (id : ObjectId) (xs : List V) :=
  match kind with
  | .array => (h.extra.arrays.contains id = true ∧ xs = []) ∧
    Ancestor h otherId id ∧ Marker h id (key kind.mark)
  | _ => Ancestor h otherId id ∧ Field kind h id xs

def load (kind : Creator) (h : Memory) (id : ObjectId) : Option (List V) := do
  return [← readV h id (key kind.slot)]

theorem field : Field kind h i xs ↔ load kind h i = some xs := by
  constructor
  · rintro ⟨v,read,rfl⟩
    exact repack (ProxyCaller.get_iff.mp read).1 rfl
  · intro ok
    obtain ⟨v,read,result⟩ := unpack ok
    cases result
    exact ⟨v,ProxyCaller.get_iff.mpr ⟨read,rfl⟩,rfl⟩

theorem checked {A : Type} {check : Option Unit} {op : Option A} {a : A} :
    (check >>= fun _ => op) = some a ↔ check = some () ∧ op = some a := by
  constructor
  · intro run
    obtain ⟨⟨⟩,ok,done⟩ := unpack run
    exact ⟨ok,done⟩
  · exact fun ⟨ok,done⟩ => repack ok done

theorem guard_true {b : Bool} : (guard (b = true) : Option Unit) = some () ↔ b = true := by
  exact ⟨guarded,fun e => by rw [e];rfl⟩

theorem first : First kind h i count xs ↔ observeFirst kind h i count = some xs := by
  cases kind with
  | array => exact (and_congr guard_true.symm reads).trans checked.symm
  | plain | bound => exact (and_congr ancestor field).trans checked.symm

def thenMark (kind : Creator) (h : Memory) (i : ObjectId) (op : Option (List V)) :
    Option (List V) := do
  instanceCheck h otherId i
  let items ← op
  let (.normal (.primitive (.flag true)),_) ← Objects.get seeMark h i (key kind.mark)
    (.object i) h.nodes.length | none
  return items

theorem after_mark {op} : thenMark kind h i op = some xs ↔
    op = some xs ∧ Ancestor h otherId i ∧ Marker h i (key kind.mark) := by
  rw [ancestor,marker]
  constructor
  · intro ok
    obtain ⟨⟨⟩,check,rest⟩ := unpack ok
    obtain ⟨items,data,tail⟩ := unpack rest
    obtain ⟨⟨tag,t⟩,marked,returned⟩ := unpack tail
    cases tag with
    | normal result =>
      cases result with
      | primitive d =>
        cases d with
        | flag b =>
          cases b with
          | false => cases returned
          | true => cases returned;exact ⟨data,check,t,marked⟩
        | _ => cases returned
      | _ => cases returned
    | _ => cases returned
  · rintro ⟨data,check,t,marked⟩
    exact repack check (repack data (repack marked rfl))

theorem second : Second kind h i xs ↔ observeSecond kind h i = some xs := by
  cases kind with
  | plain | bound => exact (and_congr ancestor field).trans checked.symm
  | array =>
    change (_ ∧ _ ) ∧ _ ↔
      ((guard (h.extra.arrays.contains i = true) : Option Unit) >>=
        fun _ => thenMark .array h i (some [])) = some xs
    rw [checked,guard_true,after_mark,Option.some.injEq]
    exact and_assoc.trans (and_congr_right fun _ => and_congr eq_comm Iff.rfl)

/-- Non-array return escapes the enclosing do expression in the
registered implementation. A separate marker obligation is needed
to expose the corresponding source assertion for these heaps. -/
theorem plain_result :
    observeSecond .plain h i = some xs ↔
      Ancestor h otherId i ∧ Field .plain h i xs :=
  second.symm

end JsProof.JSCert.Registered.ProxyDelegated
