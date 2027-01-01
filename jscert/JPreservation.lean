import JInvariant
import JProofSyntaxOps

namespace JsProof.JSCert.Typed.Invariant
open Concrete Total Total.Heap Values
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
set_option backward.match.sparseCases false

variable {s t c x r : T}

theorem Name.clean (h : Name x) : x.ok = true := by
  obtain ⟨_,rfl,_⟩ := h
  simp [units,T.ok]

theorem Primitive.clean (h : Primitive x) : x.ok = true := by
  cases h <;> simp [Concrete.undef,nullV,flag,num,units,T.ok]

theorem Value.clean (h : Value s x) : x.ok = true := by
  cases h with
  | primitive p => exact p.clean
  | object _ => simp [loc,T.ok]

theorem Value.raw (h : Value s x) : ∃ v, x = .val v := by
  cases h with
  | primitive p => cases p <;> exact ⟨_,rfl⟩
  | object _ => exact ⟨_,rfl⟩

theorem Value.location {i} (h : Value s (loc i)) : IsObj (getObj s (loc i)) := by
  cases h with
  | primitive p => cases p
  | object h => exact h

theorem StateOK.domain (h : StateOK s) (k : T) :
    IsObj (getObj s k) ↔ Bound (s.atN 0) k := by
  constructor
  · intro live
    by_cases yes : Bound (s.atN 0) k
    · exact yes
    have ok := live.clean
    unfold getObj at ok
    rw [getKey_missing yes] at ok
    simp [T.ok] at ok
  · exact fun hk => (h.objects k hk).live

theorem StateOK.builtin (h : StateOK s) {i : Nat} (hi : i < capacity) :
    IsObj (getObj s (loc i)) := by
  obtain ⟨_,alloc⟩ := h.allocation
  exact (h.domain _).mpr (alloc.preallocated i hi)

theorem StateOK.env_index (h : StateOK s) {k} (hk : Bound (s.atN 1) k) :
    ∃ n, k = index n := by
  obtain ⟨_,alloc⟩ := h.allocation
  obtain ⟨t,_,eq⟩ := alloc.envKeys _ hk
  exact ⟨t,eq⟩

theorem StateOK.env_clean (h : StateOK s) {k} (hk : Bound (s.atN 1) k) :
    k.ok = true := by
  obtain ⟨n,rfl⟩ := h.env_index hk
  simp [index,T.ok]

theorem Chain.clean {l} (h : Chain s l) (hs : StateOK s) : l.ok = true := by
  rw [h.list]
  simp only [ls,T.ok,List.all_eq_true]
  exact fun k hk => hs.env_clean (h.live k hk)

theorem Context.clean (h : Context s c) (hs : StateOK s) : c.ok = true := by
  cases h with
  | mk _ a b _ recv => simp [ctx,T.ok,flag,a.clean hs,b.clean hs,recv.clean]

theorem Context.receiver (h : Context s c) : Value s (c.atN 2) := by
  cases h with
  | mk _ _ _ _ recv => exact recv

theorem Reference.clean (h : Reference s x) (hs : StateOK s) : x.ok = true := by
  cases h with
  | env _ hk name => simp [flag,T.ok,hs.env_clean hk,name.clean]
  | property _ value _ name => simp [flag,T.ok,value.clean,name.clean]

theorem Normal.clean (h : Normal s x) (hs : StateOK s) : x.ok = true := by
  cases h with
  | empty => exact goodAtom _
  | value v => exact v.clean
  | reference ref => exact ref.clean hs

theorem Label.clean (h : Label x) : x.ok = true := by
  rcases h with rfl | ⟨_,rfl,name⟩
  · exact goodAtom _
  · simp [T.ok,name.clean]

theorem Result.clean (h : Result s r) (hs : StateOK s) : r.ok = true := by
  cases h with
  | normal v => exact goodResult _ (v.clean hs) (goodAtom _)
  | raised v | returned v => exact goodResult _ v.clean (goodAtom _)
  | stopped v lab | continued v lab =>
    rcases v with rfl | value
    · exact goodResult _ (goodAtom _) lab.clean
    · exact goodResult _ value.clean lab.clean

theorem Outcome.clean (h : Outcome x) : x.ok = true := by
  cases h with
  | diverged => exact goodAtom _
  | terminated hs hr => simp [T.ok,hs.clean,hr.clean hs]

theorem Answer.clean {a} (h : Answer s a x) (hs : StateOK s) : x.ok = true := by
  cases h with
  | value v => exact v.clean
  | reference ref => exact ref.clean hs
  | integer | descriptor | own => simp [T.ok]
  | string n => exact n.clean
  | missing => exact goodAtom _
  | pair a b => simp [Concrete.pair,T.ok,a.clean,b.clean]
  | list all =>
    simp only [ls,T.ok,List.all_eq_true]
    exact fun x mem => (all x mem).clean

theorem Reply.clean {a} (h : Reply a x) : x.ok = true := by
  cases h with
  | returned hs answer => simp [T.ok,hs.clean,answer.clean hs]
  | abrupt out _ => simp [T.ok,out.clean]

theorem Source.clean {a} (h : Source a x) : x.ok = true := by
  induction h using Source.rec (motive_2 := fun _ xs _ => xs.all T.ok = true) with
  | node _ _ _ _ ih => simp [T.ok,ih]
  | nil | none | null | emptyLabel => exact goodAtom _
  | cons _ _ a b =>
    simp only [ls,T.ok] at b
    simp [ls,T.ok,a,b]
  | some _ ih => simp [present,T.ok,ih]
  | pair _ _ a b => simp [Concrete.pair,T.ok,a,b]
  | text n => exact n.clean
  | flag | number | boolLiteral | numberLiteral | numberName => simp [Concrete.flag,num,T.ok]
  | name n | stringName n => simp [T.ok,n.clean]
  | unary | binary => exact goodAtom _
  | forIn _ _ _ _ a b c d => simp [T.ok,a,b,c,d]
  | forInVar _ n _ _ _ a b c d => simp [T.ok,n.clean,a,b,c,d]
  | noArgs => rfl
  | args _ _ a b => simp [a,b]

theorem Code.clean {a} (h : Code s a x) (hs : StateOK s) : x.ok = true := by
  induction h using Code.rec (motive_2 := fun _ xs _ => xs.all T.ok = true) with
  | source e | expr e | stat e | prog e => exact e.clean
  | literal p => exact p.clean
  | answer r => exact r.clean hs
  | object | pre => simp [loc,T.ok]
  | environment k => exact hs.env_clean k
  | context c => exact c.clean hs
  | normal n => exact n.clean hs
  | result r => exact r.clean hs
  | reply r _ => exact r.clean
  | out o _ => exact o.clean
  | none | nil => exact goodAtom _
  | some _ a => simp [present,T.ok,a]
  | pair _ _ a b => simp [Concrete.pair,T.ok,a,b]
  | cons _ _ a b =>
    simp only [ls,T.ok] at b
    simp [ls,T.ok,a,b]
  | node _ _ _ ih => simp [T.ok,ih]
  | noArgs => rfl
  | args _ _ a b => simp [a,b]

theorem entered {a} (hs : StateOK s) (hc : Context s c) (hx : Code s a x) :
    At s c a x := ⟨hs,hc,hc.clean hs,hx.clean hs,hx⟩

theorem initial_chain : Chain initial rootLex :=
  ⟨rfl,global_scope.unique,rfl,fun k mem => (env_domain k).mpr (List.mem_singleton.mp mem)⟩

theorem prototype_cases {i : Nat} (hi : i < capacity) :
    prototype i = nullV ∨ ∃ j, prototype i = loc j := by
  obtain ⟨a,u,m,eq,_⟩ := Heap.lookup hi
  rw [prototype,eq]
  change (a.prototype.map loc).getD nullV = nullV ∨ ∃ j, (a.prototype.map loc).getD nullV = loc j
  cases a.prototype with
  | none => exact .inl rfl
  | some j => exact .inr ⟨j,rfl⟩

theorem initial_ends {i} (hi : i < capacity) : Ends initial (loc i) := by
  rcases prototype_cases hi with done | ⟨j,first⟩
  · exact .root done
  apply Ends.next first
  rcases prototype_cases (prototype_edge hi first).1 with done | ⟨k,second⟩
  · exact .root done
  exact .next second (.root (prototype_depth hi first second).2)

theorem initial_state : StateOK initial := by
  refine ⟨initial_ok,⟨1,allocation_start⟩,initial_linked,global_record,?_,?_⟩
  · intro k bound
    obtain ⟨i,hi,rfl⟩ := (key_domain k).mp bound
    obtain ⟨live,mapped,uniq⟩ := (Heap.lookup hi).allocated
    refine ⟨live,uniq,mapped,?_,initial_ends hi,?_⟩
    · obtain ⟨a,u,m,eq,_⟩ := Heap.lookup hi
      exact ⟨u,by rw [eq]; rfl⟩
    · exact (scope_slot hi).imp_right fun eq => ⟨rootLex,eq,initial_chain⟩
  · intro k bound
    rw [(env_domain k).mp bound,global_record]
    exact .object false (Heap.lookup (by decide : 21 < capacity)).allocated.1

theorem initial_context (b : Bool) : Context initial (ctx rootLex rootLex (loc 21) (flag b)) :=
  .mk b initial_chain initial_chain ⟨[],rfl⟩ (.object (initial_state.builtin (by decide)))

theorem state_projection : F.state_initial_0.val = initial := by rfl

theorem initial_typed_state : StateOK F.state_initial_0.val := by
  rw [state_projection]
  exact initial_state

theorem node_eq {k : String} {xs : List T}
    (r : route k xs.length = some (k,xs.length,"node")) (ok : xs.all T.ok = true) :
    op {} k xs = .node k xs := by
  unfold route at r
  simp [op,ok,r]

theorem compute_eq {k : String} {xs : List T} {v : T}
    (r : route k xs.length = some (k,xs.length,"compute")) (ok : xs.all T.ok = true)
    (eval : compute {} k xs = some v) : op {} k xs = v := by
  unfold route at r
  simp [op,ok,r,eval]

theorem projection {b : E .t_bool} {v : Bool} (h : b.val = flag v) :
    (F.execution_ctx_initial_1 b).val = ctx rootLex rootLex (loc 21) (flag v) := by
  change op {} "execution_ctx_initial" [b.val] = _
  rw [h]
  exact compute_eq r186 (by simp [flag,T.ok]) rfl

theorem initial_typed_context {b : E .t_bool} {v : Bool} (h : b.val = flag v) :
    Context F.state_initial_0.val (F.execution_ctx_initial_1 b).val := by
  rw [state_projection,projection h]
  exact initial_context v

end JsProof.JSCert.Typed.Invariant
