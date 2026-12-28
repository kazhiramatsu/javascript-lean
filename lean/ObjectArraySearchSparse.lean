import ObjectArraySearchSchedule

/-!
Collect a finite proposal from ordinary visible properties. Soundness
does not rely on completeness or sorting of the proposal. Successful
answers agree with the original position-by-position search.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.ArraySearch.Gap
open Values

variable {S : Type}

def insert (n : Nat) : List Nat → List Nat
  | [] => [n]
  | i::is => if n < i then n::i::is else if n = i then i::is else i::insert n is

def consider (w : Window) (found : List Nat) (k : Key) : List Nat :=
  match k.arrayIndex with
  | none => found
  | some i =>
    if w.descending then
      if i < w.count then insert (w.count-(i+1)) found else found
    else if w.skip ≤ i ∧ i < w.length then insert (i-w.skip) found else found

def positions (w : Window) (h : Heap S) (id : ObjectId) : Nat → List Nat
  | 0 => []
  | n+1 =>
    match h.node id with
    | none => []
    | some o =>
      let higher := match o.prototype with
        | none => []
        | some parent => positions w h parent n
      o.creationOrder.foldl (consider w) higher

def propose (q : Query S) (h : Heap S) := positions q.window h q.receiver h.nodes.length

def runWith (plan : Query S → Heap S → List Nat) (ops : Ops S) (h : Heap S)
    (r : Request) : Option (Outcome S Value) := do
  let (.normal q,t) ← prepare ops h r | none
  let out ← path q t 0 (plan q t)
  return out.map (answer r.method)

def run (ops : Ops S) (h : Heap S) (r : Request) := runWith propose ops h r

def Replayed (ops : Ops S) (h : Heap S) (r : Request) (z : Outcome S Value) :=
  ∃ tr, Searches ops h r tr ∧ (tr.result.map (answer r.method),tr.heap) = z

variable {ops : Ops S} {h t : Heap S} {r : Request} {z other : Outcome S Value}
  {plan alternative : Query S → Heap S → List Nat} {q : Query S}

theorem after_length {i n} (done : afterLength ops r i n h = some (.normal q,t)) :
    q.ops = ops ∧ q.method = r.method ∧ q.receiver = i ∧ q.needle = r.needle ∧
      q.window.length = n := by
  unfold afterLength at done
  cases n with
  | zero =>
    cases done
    exact ⟨rfl,rfl,rfl,rfl,window_length ..⟩
  | succ n =>
    cases offset : r.fromIndex with
    | none =>
      rw [offset] at done
      cases done
      exact ⟨rfl,rfl,rfl,rfl,window_length ..⟩
    | some v =>
      rw [offset] at done
      obtain ⟨⟨status,_⟩,_,more⟩ := Assign.map_some done
      cases status with
      | normal => cases more;exact ⟨rfl,rfl,rfl,rfl,window_length ..⟩
      | _ => cases more

theorem ready_ops (ok : prepare ops h r = some (.normal q,t)) :
    q.ops = ops ∧ q.method = r.method ∧ q.needle = r.needle := by
  obtain ⟨⟨boxed,_⟩,_,after⟩ := Assign.bind_some_iff.mp ok
  cases boxed with
  | normal =>
    obtain ⟨⟨size,_⟩,_,rest⟩ := Assign.bind_some_iff.mp after
    cases size with
    | normal =>
      obtain ⟨⟨count,_⟩,_,last⟩ := Assign.bind_some_iff.mp rest
      cases count with
      | normal =>
        obtain ⟨base,method,_,needle,_⟩ := after_length last
        exact ⟨base,method,needle⟩
      | _ => cases last
    | _ => cases rest
  | _ => cases after

theorem run_sound (plain : Plain ops) (ok : runWith plan ops h r = some z) :
    Replayed ops h r z := by
  obtain ⟨⟨result,t⟩,start,rest⟩ := Assign.bind_some_iff.mp ok
  cases result with
  | normal q =>
    obtain ⟨_,done,last⟩ := Assign.bind_some_iff.mp rest
    have base : Plain q.ops := by rw [(ready_ops start).1];exact plain
    obtain ⟨tr,steps,rfl⟩ := path_sound base done
    cases last
    exact ⟨tr,.ready start steps,rfl⟩
  | _ => cases rest

theorem unabridged (proof : Replayed ops h r z) :
    ∃ fuel, ∀ n, fuel ≤ n → invoke ops h r n = some z := by
  obtain ⟨tr,exec,eq⟩ := proof
  exact ⟨tr.keys.length,fun _ bound => invoke_iff.mpr ⟨tr,exec,bound,eq⟩⟩

theorem agreement (proof : Replayed ops h r z) (normal : Replayed ops h r other) : z = other := by
  obtain ⟨a,x,rfl⟩ := proof
  obtain ⟨b,y,rfl⟩ := normal
  rw [x.deterministic y]

theorem plan_independent (plain : Plain ops)
    (a : runWith plan ops h r = some z)
    (b : runWith alternative ops h r = some other) : z = other :=
  agreement (run_sound plain a) (run_sound plain b)

end JsProof.Objects.ArraySearch.Gap
