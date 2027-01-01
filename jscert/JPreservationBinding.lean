import JPreservationAllocation
import JPreservationEffect

/-!
The lexical environments in JsPrettyRules.v 700–717. The catch name
is introduced in a fresh declarative record, initialized to undefined
and then assigned the thrown value. The variable environment stays put.
-/
namespace JsProof.JSCert.Typed.Invariant.Catch
open Concrete Total Total.Heap Window Control
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

variable {s c v k d m x : T} {n : Nat}

def fixedKey := atom "mutability_nondeletable"
def cell (k v : T) := putKey nilV k (pair fixedKey v)
def opened (s : T) (n : Nat) := insertEnv s n (envDecl nilV)
def written (s : T) (n : Nat) (k v : T) := insertEnv s n (envDecl (cell k v))
def chain (c : T) (n : Nat) := ls (index n :: (c.atN 0).args)
def caughtCtx (c : T) (n : Nat) := c.replaceAt 0 (chain c n)

theorem put_twice (map key x y : T) : putKey (putKey map key x) key y = putKey map key y := by
  have same : (key == key) = true := (T.beq_iff _ _).mpr rfl
  change ls (pair key y ::
      ((pair key x :: map.args.filter (fun p => p.atN 0 != key)).filter
        (fun p => p.atN 0 != key))) = _
  have first : (pair key x).atN 0 = key := rfl
  simp [first,bne,same,List.filter_filter]
  rfl

theorem replace_cell (a : Allocation s n) (old new : T) :
    envWrite (insertEnv s n old) (index n) new = insertEnv s n new := by
  obtain ⟨m,e,rfl⟩ := a.layout
  change frame m (putKey (putKey e (index n) old) (index n) new) (n + 1) =
    frame m (putKey e (index n) new) (n + 1)
  rw [put_twice]

theorem binding (key : Name k) (value : Value s v) : Bindings s (cell k v) := by
  refine ⟨rfl,UniqueKeys.put (m := nilV) List.nodup_nil _ _,?_⟩
  intro p mem
  change p ∈ [pair k (pair fixedKey v)] at mem
  have eq := List.mem_singleton.mp mem
  exact ⟨k,fixedKey,v,eq,key,.inr (.inl rfl),value⟩

theorem written_ok (hs : StateOK s) (a : Allocation s n) (key : Name k) (value : Value s v) :
    StateOK (written s n k v) :=
  hs.insert_environment a (.declarative (binding key value))

theorem opened_ok (hs : StateOK s) (a : Allocation s n) : StateOK (opened s n) :=
  hs.insert_environment a (empty_record s)

theorem opened_read (a : Allocation s n) :
    getKey ((opened s n).atN 1) (index n) = envDecl nilV :=
  (a.env_alloc nilV (envDecl nilV)).2.2.1

theorem written_read (a : Allocation s n) (k v : T) :
    getKey ((written s n k v).atN 1) (index n) = envDecl (cell k v) :=
  (a.env_alloc nilV (envDecl (cell k v))).2.2.1

theorem written_lookup (a : Allocation s n) (k v : T) :
    getKey ((getKey ((written s n k v).atN 1) (index n)).atN 0) k = pair fixedKey v := by
  rw [written_read a k v]
  exact getKey_put nilV k (pair fixedKey v) _

theorem written_distinct (a : Allocation s n) (k v : T) : written s n k v ≠ s := by
  intro e
  have h := written_read a k v
  rw [e,a.fresh.2] at h
  exact (by decide : ("None" : String) ≠ "env_record_decl") (T.node.inj h).1

theorem written_frame (a : Allocation s n) (k v : T) : Extends s (written s n k v) :=
  env_frame a _

theorem lexical (hc : Context s c) : Chain s (c.atN 0) := by
  cases hc with
  | mk _ chain _ _ _ => exact chain

theorem scoped_ok (hs : StateOK s) (hc : Context s c) (a : Allocation s n) (k v : T) :
    Context (written s n k v) (caughtCtx c n) := by
  have frame := (written_frame a k v).later hs
  cases hc with
  | @mk lex variables recv strict chain vars suffix value =>
    obtain ⟨prior,eq⟩ := suffix
    exact .mk strict (chain.push a _) (vars.later frame) ⟨index n :: prior,by
      change index n :: lex.args = (index n :: prior) ++ variables.args
      rw [eq]; rfl⟩ (value.later frame)

theorem scoped_receiver (hc : Context s c) (n : Nat) : (caughtCtx c n).atN 2 = c.atN 2 := by
  cases hc <;> rfl

theorem index_clean (n : Nat) : (index n).ok = true := by simp [index,T.ok]

theorem chain_clean (hs : StateOK s) (hc : Context s c) (n : Nat) :
    (chain c n).ok = true := by
  have h := lexical hc
  have old : (c.atN 0).args.all T.ok = true := by
    have ok := h.clean hs
    rw [h.list] at ok
    simpa [ls,T.ok] using ok
  simp [chain,ls,T.ok,index_clean,old]

end JsProof.JSCert.Typed.Invariant.Catch
