import JRestoreKinds

/-! Restore the typed shell of lists, options, completions and
specification replies. The legacy sort tests inspect only a tag
or an arity. Element and state witnesses are explicit. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Restore
open Concrete Typed Erasure


def Elements (a : Ty) (x : T) : Prop := ∀ v ∈ x.args, Has a v

theorem listValues {a : Ty} (xs : List T)
    (clean : xs.all T.ok = true) (items : ∀ x ∈ xs, Has a x) : Has (.seq a) (ls xs) := by
  induction xs with
  | nil => exact (F.nil_0 (a := a)).property
  | cons x xs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at clean
    have head := items x (by simp)
    have tail := ih clean.2 (fun v hv => items v (List.mem_cons_of_mem x hv))
    have p : (ls xs).ok = true := by simp only [ls,T.ok,clean.2]
    have e : op {} "::" [x,ls xs] = ls (x :: xs) := by
      simp only [op,clean.1,p,List.all_cons,List.all_nil]
      rfl
    rw [← e]
    exact (F.sym47 ⟨_,head⟩ ⟨_,tail⟩).property

theorem listShell {a : Ty} {x : T}
    (tag : x.tag = "list") (clean : x.ok = true) (items : Elements a x) :
    Has (.seq a) x := by
  cases x with
  | node k xs =>
    change k = "list" at tag
    subst k
    simp only [T.ok] at clean
    exact listValues xs clean items
  | _ => exact False.elim ((by decide : "" ≠ "list") tag)

theorem sequence {s : String} {a : Ty} (v : Slot s)
    (prefixOk : "list ".toList <+: s.toList) (items : Elements a v.val) :
    Has (.seq a) v.val := by
  have h := v.property
  simp only [sortOK,ok v,hits prefixOk] at h
  have t : (v.val.tag == "list") = true := h
  exact listShell (eq_of_beq t) (ok v) items

inductive NamedList : String → Prop where
  | lexical : NamedList "lexical_env"
  | labels : NamedList "label_set"
  | props : NamedList "propdefs"

theorem namedList {s : String} {a : Ty} (v : Slot s)
    (tag : NamedList s) (items : Elements a v.val) : Has (.seq a) v.val := by
  have h := v.property
  apply listShell _ (ok v) items
  apply eq_of_beq
  cases tag <;> simp (disch := decide) only [sortOK,misses,ok v] at h <;> exact h

theorem optionShell {a : Ty} {x : T}
    (tag : x = absent ∨ x.tag = "Some" ∧ x.args.length = 1)
    (clean : x.ok = true) (items : Elements a x) : Has (.opt a) x := by
  rcases tag with absentEq | ⟨tag,shape⟩
  · rw [absentEq]
    exact (F.None_0 (a := a)).property
  cases x with
  | node k xs =>
    change k = "Some" at tag
    subst k
    change xs.length = 1 at shape
    obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp shape
    have p : Has a v := items v (by simp [T.args])
    simp only [T.ok,List.all_cons,List.all_nil,Bool.and_true] at clean
    have e : op {} "Some" [v] = .node "Some" [v] := by
      simp only [op,clean,List.all_cons,List.all_nil]
      rfl
    rw [← e]
    exact (F.Some_1 ⟨_,p⟩).property
  | _ => exact False.elim ((by decide : "" ≠ "Some") tag)

theorem option {s : String} {a : Ty} (v : Slot s)
    (notList : ¬"list ".toList <+: s.toList)
    (prefixOk : "option ".toList <+: s.toList) (items : Elements a v.val) :
    Has (.opt a) v.val := by
  have h := v.property
  simp only [sortOK,ok v,misses notList,hits prefixOk] at h
  have t : (v.val == absent || (v.val.tag == "Some" && v.val.args.length == 1)) = true := h
  apply optionShell _ (ok v) items
  simpa [T.beq_iff] using t

/-- The list and object histories of the store are not reproduced by
the shallow state tag, so a state origin remains a premise. -/
def OutcomeReady (x : T) : Prop :=
  x = atom "out_div" ∨ ∃ s r, x = .node "out_ter" [s,r] ∧
    Has .t_state s ∧ Has .t_res r ∧ r.tag = "res"

theorem terminal {x : T} (clean : x.ok = true) (shape : OutcomeReady x) : Has .t_out x := by
  rcases shape with e | ⟨s,r,e,hs,hr,tag⟩
  · rw [e]; exact .diverge
  subst x
  simp only [T.ok,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true] at clean
  have eq : op {} "out_ter" [s,r] = .node "out_ter" [s,r] := by
    rw [raw_out _ _ clean.2,clean.1,ite_eq_left rfl]
    simp [Concrete.normal,tag]
  rw [← eq]
  exact (F.out_ter_2 ⟨_,hs⟩ ⟨_,hr⟩).property

def ReplyReady (a : Ty) (x : T) : Prop :=
  (∃ s v, x = .node "specret_val" [s,v] ∧ Has .t_state s ∧ Has a v) ∨
  (∃ o, x = .node "specret_out" [o] ∧ OutcomeReady o)

theorem reply {a : Ty} {x : T} (clean : x.ok = true) (ready : ReplyReady a x) :
    Has (.reply a) x := by
  rcases ready with ⟨s,v,e,hs,hv⟩ | ⟨o,e,h⟩
  · subst x
    simp only [T.ok] at clean
    have eq : op {} "ret" [s,v] = .node "specret_val" [s,v] := by
      simp only [op,clean]
      rfl
    rw [← eq]
    exact (F.ret_2 ⟨_,hs⟩ ⟨_,hv⟩).property
  · subst x
    simp only [T.ok,List.all_cons,List.all_nil,Bool.and_true] at clean
    exact .abnormal a (terminal clean h)

end JsProof.JSCert.Restore

#print axioms JsProof.JSCert.Restore.listValues
#print axioms JsProof.JSCert.Restore.listShell
#print axioms JsProof.JSCert.Restore.sequence
#print axioms JsProof.JSCert.Restore.namedList
#print axioms JsProof.JSCert.Restore.optionShell
#print axioms JsProof.JSCert.Restore.option
#print axioms JsProof.JSCert.Restore.terminal
#print axioms JsProof.JSCert.Restore.reply
