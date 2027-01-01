import JSitePlain

/-!
Discard graph and allocation facts only after using them to exclude
symbols in saved references, active contexts and heap slots. This is
a weakening of the invariant, not a preservation proof for the heap.
-/
namespace JsProof.JSCert.Typed.NoSymbols
open Concrete Invariant
set_option maxRecDepth 18000
set_option maxHeartbeats 3500000
set_option backward.match.sparseCases false
set_option Elab.async false

variable {s x y : T} {a : Ty}

theorem named (h : Invariant.Name x) : Free x := by
  obtain ⟨_,rfl,_⟩ := h
  trivial

theorem value (h : Invariant.Value s x) : Free x := by
  cases h with
  | object => trivial
  | primitive p => cases p <;> trivial

theorem source (h : Source a x) : Free x := by
  induction h using Source.rec (motive_2 := fun _ xs _ => FreeList xs) with
  | noArgs => trivial
  | args _ _ a b => exact ⟨a,b⟩
  | node _ _ _ _ p => exact node p
  | cons _ _ a b => exact node ⟨a,b⟩
  | some _ a => exact a.wrap
  | pair _ _ a b => exact a.both b
  | text t => exact named t
  | name t | stringName t => exact node ⟨named t,trivial⟩
  | forIn _ _ _ _ a b c d => exact node ⟨a,b,c,d,trivial⟩
  | forInVar _ t _ _ _ a b c d => exact node ⟨a,named t,b,c,d,trivial⟩
  | _ => exact (by repeat' constructor)

theorem state (h : StateOK s) : Free s := Free.connected h.linked

theorem bound (ok : StateOK s) (h : Total.Heap.Bound (s.atN 1) x) : Free x := by
  obtain ⟨_,rfl⟩ := ok.env_index h
  trivial

theorem chain (ok : StateOK s) (h : Chain s x) : Free x := by
  have good := FreeList.each (xs:=x.args) fun l m => bound ok (h.live l m)
  rw [h.list]
  exact node good

theorem context (ok : StateOK s) (h : Invariant.Context s x) : Free x := by
  cases h with
  | mk _ l r _ v => exact node ⟨chain ok l,chain ok r,value v,trivial,trivial⟩

theorem reference (ok : StateOK s) (h : Invariant.Reference s x) : Free x := by
  cases h with
  | env _ b n => exact node ⟨node ⟨bound ok b,trivial⟩,named n,trivial,trivial⟩
  | property _ v _ n => exact node ⟨node ⟨value v,trivial⟩,named n,trivial,trivial⟩

theorem label (h : Invariant.Label x) : Free x := by
  rcases h with rfl | ⟨_,rfl,n⟩
  · trivial
  · exact node ⟨named n,trivial⟩

theorem normal (ok : StateOK s) (h : Normal s x) : Free x := by
  cases h with
  | empty => trivial
  | value v => exact value v
  | reference r => exact reference ok r

theorem completion (ok : StateOK s) (h : Invariant.Result s x) : Free x := by
  cases h with
  | normal v => exact (normal ok v).result (by trivial)
  | raised v | returned v => exact (value v).result (by trivial)
  | stopped v l | continued v l =>
    rcases v with rfl | some
    · exact Free.result (by trivial) (label l)
    · exact (value some).result (label l)

theorem outcome (h : Invariant.Outcome x) : Free x := by
  cases h with
  | diverged => trivial
  | terminated s r => exact (state s).out (completion s r)

theorem answer (ok : StateOK s) (h : Answer s a x) : Free x := by
  cases h with
  | value v => exact value v
  | reference r => exact reference ok r
  | integer | missing => trivial
  | string n => exact named n
  | descriptor d =>
    rw [Free]
    intro v eq
    exact value (d.value v eq)
  | own d => exact Free.connected (s:=s) (by rw [Total.Heap.Linked]; exact d)
  | pair v w => exact (value v).both (value w)
  | list vs => exact node (FreeList.each fun t m => value (vs t m))

theorem reply (h : Invariant.Reply a x) : Free x := by
  cases h with
  | returned ok a => exact node ⟨state ok,answer ok a,trivial⟩
  | abrupt o _ => exact node ⟨outcome o,trivial⟩

theorem code (ok : StateOK s) (h : Code s a x) : Free x := by
  induction h using Code.rec (motive_2 := fun _ xs _ => FreeList xs) with
  | noArgs => trivial
  | args _ _ a b => exact ⟨a,b⟩
  | node _ _ _ xs => exact node xs
  | source p | expr p | stat p | prog p => exact source p
  | literal p => cases p <;> trivial
  | answer p => exact answer ok p
  | object | pre | none | nil => trivial
  | environment b => exact bound ok b
  | context c => exact context ok c
  | normal p => exact normal ok p
  | result p => exact completion ok p
  | reply p _ => exact reply p
  | out p _ => exact outcome p
  | some _ a => exact a.wrap
  | pair _ _ a b => exact a.both b
  | cons _ _ a b => exact node ⟨a,b⟩

def Before : Judgment → Prop
  | .javascript p _ => Free p.val
  | .expr s c x _ => Free s.val ∧ Free c.val ∧ Free x.val
  | .stat s c x _ => Free s.val ∧ Free c.val ∧ Free x.val
  | .prog s c x _ => Free s.val ∧ Free c.val ∧ Free x.val
  | .spec s c x _ => Free s.val ∧ Free c.val ∧ Free x.val

def After : Judgment → Prop
  | .javascript _ o | .expr _ _ _ o | .stat _ _ _ o | .prog _ _ _ o => Free o.val
  | .spec _ _ _ o => Free o.val

theorem from_input {j : Judgment} (h : InputOK j) : Before j := by
  cases j with
  | javascript => exact source h.2
  | expr | stat | prog | spec =>
    exact ⟨state h.state,context h.state h.context,code h.state h.code⟩

theorem from_output {j : Judgment} (h : OutputOK j) : After j := by
  cases j with
  | javascript | expr | stat | prog => exact outcome h.2
  | spec => exact reply h.2

end JsProof.JSCert.Typed.NoSymbols
