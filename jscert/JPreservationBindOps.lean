import JPreservationBinding

/-!
The six environment transitions in JsPrettyRules.v pass through guards
and computed terms. These lemmas invert and construct both operations
directly on the concrete heap, with aliasing resolved by key lookup.
-/
namespace JsProof.JSCert.Typed.Invariant.Catch
open Concrete Total Total.Heap Window Control
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false


variable {s k v m u l x y z : T} {n : Nat}

theorem four_ok (a : x.ok = true) (b : y.ok = true) (c : z.ok = true) (d : v.ok = true) :
    [x,y,z,v].all T.ok = true := by simp [a,b,c,d]

theorem five_ok (a : x.ok = true) (b : y.ok = true) (c : z.ok = true) (d : v.ok = true)
    (e : u.ok = true) : [x,y,z,v,u].all T.ok = true := by simp [a,b,c,d,e]

theorem quad {a b c d : T} (h : [x,y,z,v] = [a,b,c,d]) :
    x = a ∧ y = b ∧ z = c ∧ v = d :=
  ⟨(List.cons.inj h).1,triple (List.cons.inj h).2⟩

theorem quint {a b c d e : T} (h : [x,y,z,v,u] = [a,b,c,d,e]) :
    x = a ∧ y = b ∧ z = c ∧ v = d ∧ u = e :=
  ⟨(List.cons.inj h).1,quad (List.cons.inj h).2⟩

theorem fixed_clean : fixedKey.ok = true := by simp [fixedKey,atom,T.ok]
theorem undef_clean : Concrete.undef.ok = true := Primitive.clean .undef

theorem cell_clean (key : Name k) (value : v.ok = true) : (cell k v).ok = true := by
  change (ls [pair k (pair fixedKey v)]).ok = true
  simp [ls,pair,T.ok,key.clean,fixed_clean,value]

theorem decl_clean (h : v.ok = true) : (envDecl v).ok = true := by
  simp [envDecl,T.ok,h]

theorem decl_node (h : v.ok = true) : op {} "env_record_decl" [v] = envDecl v :=
  node_eq r180 (single_ok h)

theorem decl_same (h : op {} "env_record_decl" [x] = envDecl v) : x = v :=
  singleton (unwrap r180 h).2

theorem decl_ne_object (h : op {} "env_record_object" [x,y] = envDecl v) : False :=
  (by decide : ("env_record_object" : String) ≠ "env_record_decl") (unwrap r181 h).1

theorem default_false : op {} "unsome_default" [no,absent] = no :=
  compute_eq r1013 (by simp [no,flag,absent,atom,T.ok]) rfl

theorem fixed_binding : op {} "mutability_of_bool" [no] = fixedKey :=
  compute_eq r313 (single_ok (Primitive.clean (.boolean false))) rfl

theorem fixed_mutable : op {} "mutability_is_mutable" [fixedKey] = yes :=
  compute_eq r312 (single_ok fixed_clean) rfl

theorem not_bound (key : Name k) : op {} "decl_env_record_indom" [nilV,k] = no := by
  apply compute_eq r156 (both_ok (by simp [nilV,atom,T.ok]) key.clean)
  change some (flag (absent != absent)) = some no
  rw [bne,(T.beq_iff _ _).mpr rfl]
  rfl

private theorem equal_keys (h : flag (x == y) = yes) : x = y := by
  apply (T.beq_iff _ _).mp
  cases e : x == y
  · rw [e] at h
    cases h
  · rfl

theorem read_env (h : op {} "env_record_binds" [s,l,v] = yes) :
    v = getKey (s.atN 1) l := by
  have ok := inputs (show (op {} "env_record_binds" [s,l,v]).ok = true by rw [h]; exact Primitive.clean (.boolean true))
  exact (equal_keys ((compute_eq (v := flag (getKey (s.atN 1) l == v)) r179 ok rfl).symm.trans h)).symm

theorem read_cell (h : op {} "decl_env_record_binds" [cell k v,k,m,u] = yes) :
    m = fixedKey ∧ u = v := by
  have ok := inputs (show (op {} "decl_env_record_binds" [cell k v,k,m,u]).ok = true by rw [h]; exact Primitive.clean (.boolean true))
  have eq := equal_keys ((compute_eq
    (v := flag (getKey (cell k v) k == pair m u)) r155 ok rfl).symm.trans h)
  have hit : getKey (cell k v) k = pair fixedKey v := getKey_put nilV k (pair fixedKey v) _
  exact pair_args (T.node.inj (eq.symm.trans hit)).2

theorem reads_env (hs : StateOK s) (hl : l.ok = true) (hv : v.ok = true)
    (hit : getKey (s.atN 1) l = v) : op {} "env_record_binds" [s,l,v] = yes := by
  apply compute_eq r179 (three_ok hs.clean hl hv)
  change some (flag (getKey (s.atN 1) l == v)) = some yes
  rw [(T.beq_iff _ _).mpr hit]
  rfl

theorem reads_cell (key : Name k) (hv : v.ok = true) :
    op {} "decl_env_record_binds" [cell k v,k,fixedKey,v] = yes := by
  apply compute_eq r155 (four_ok (cell_clean key hv) key.clean fixed_clean hv)
  change some (flag (getKey (cell k v) k == pair fixedKey v)) = some yes
  rw [(T.beq_iff _ _).mpr (show getKey (cell k v) k = pair fixedKey v from
    getKey_put nilV k (pair fixedKey v) _)]
  rfl

private theorem write (hs : StateOK s) (key : Name k) (hv : v.ok = true)
    (hit : getKey (s.atN 1) (index n) = envDecl x) :
    op {} "env_record_write_decl_env" [s,index n,k,fixedKey,v] =
      envWrite s (index n) (envDecl (putKey x k (pair fixedKey v))) := by
  apply compute_eq r183 (five_ok hs.clean (index_clean n) key.clean fixed_clean hv)
  change some (if (getKey (s.atN 1) (index n)).tag == "env_record_decl" then
    envWrite s (index n)
      (envDecl (putKey ((getKey (s.atN 1) (index n)).atN 0) k (pair fixedKey v))) else s) = _
  rw [hit]
  rfl

theorem write_new (hs : StateOK s) (a : Allocation s n) (key : Name k) :
    op {} "env_record_write_decl_env" [opened s n,index n,k,fixedKey,Concrete.undef] =
      written s n k Concrete.undef := by
  rw [write (opened_ok hs a) key undef_clean (opened_read a)]
  exact replace_cell a _ _

theorem write_assigned (hs : StateOK s) (a : Allocation s n) (key : Name k) (hv : Value s v) :
    op {} "env_record_write_decl_env" [written s n k Concrete.undef,index n,k,fixedKey,v] =
      written s n k v := by
  rw [write (written_ok hs a key (.primitive .undef)) key hv.clean (written_read a _ _)]
  unfold cell
  rw [put_twice]
  exact replace_cell a _ _

theorem void_eq (hs : StateOK s) : op {} "out_void" [s] = normalOut s emptyRV :=
  compute_eq r380 (single_ok hs.clean) rfl

theorem void_input (h : op {} "out_void" [x] = normalOut s emptyRV) : x = s := by
  have ok := node_inputs h
  rw [compute_eq (v := normalOut x emptyRV) r380 ok rfl] at h
  exact (pair_args (T.node.inj h).2).1

end JsProof.JSCert.Typed.Invariant.Catch
