import JRestoreBase

/-! Restoration of quantifiers over the legacy domain. A missing
parse table entry must not be reinterpreted as a syntax error. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Restore
open Concrete Typed Erasure

theorem plain (cfg : Input) {k : String} (xs : List T) (h : k ≠ "parse") :
    op cfg k xs = op {} k xs := except_parse cfg k xs h

theorem abnormalResult (kind : Slot "Type") (o : Slot "out") :
    op {} "@specret_out" [kind.val,o.val] = .node "specret_out" [o.val] := by
  simp only [op,ok kind,ok o,List.all_cons,List.all_nil]
  rfl

theorem parseIff (cfg : Input) (x : Slot "string") (b : Slot "bool") (p : Slot "prog") :
    op cfg "parse" [x.val,b.val,p.val] = yes ↔
      parseEntry cfg x.val b.val = some (some p.val) := by
  have e : op cfg "parse" [x.val,b.val,p.val] =
      flag (parseEntry cfg x.val b.val == some (some p.val)) := by
    simp only [op,ok x,ok b,ok p,List.all_cons,List.all_nil]
    rfl
  rw [e]
  cases parseEntry cfg x.val b.val with
  | none => simp [yes,flag]
  | some ans =>
    cases ans <;> simp [yes,flag,T.beq_iff]

def CoveredParse (cfg : Input) (s b : T) : Prop :=
  ∃ result, parseEntry cfg s b = some result ∧
    ∀ t, result = some t → sortOK "prog" t = true

theorem parseFailure (cfg : Input) (x : Slot "string") (b : Slot "bool")
    (coverage : CoveredParse cfg x.val b.val)
    (miss : ∀ p : Slot "prog", op cfg "parse" [x.val,b.val,p.val] ≠ yes) :
    parseEntry cfg x.val b.val = some none := by
  obtain ⟨_|p,entry,good⟩ := coverage
  · exact entry
  · exact False.elim (miss ⟨p,good p rfl⟩ ((parseIff _ _ _ _).mpr entry))

/-- Only the primitive value actually visible through the receiver
matters. No claim that all values produced by Has have valid tags. -/
def Visible (c s v w : T) : Bool :=
  if v.ty != "object" then v == w else
    slot (getObj s v) "object_class_" == c && slot (getObj s v) "object_prim_value_" == present w

def ViewReady (t : Ty) (sort : String) (c s v : T) : Prop :=
  ∀ a, Has t a → a.ok = true → Visible c s v (asVal a) = true → sortOK sort (asVal a) = true

theorem visibleAbsent {c s v w : T} {sort : String}
    (test : ∀ u : Slot sort, op {} "value_viewable_as" [c,s,v,u.val] ≠ yes)
    (covers : Visible c s v w = true → sortOK sort w = true) :
    op {} "value_viewable_as" [c,s,v,w] ≠ yes := by
  intro found
  cases h : [c,s,v,w].all T.ok with
  | false =>
    have bad : op {} "value_viewable_as" [c,s,v,w] = .fault "value_viewable_as" := by
      simp [op,h]
    rw [bad] at found
    contradiction
  | true =>
    have okView : op {} "value_viewable_as" [c,s,v,w] = flag (Visible c s v w) := by
      simp only [op,h]
      rfl
    have good : Visible c s v w = true := by simpa [okView,flag,yes] using found
    exact test ⟨w,covers good⟩ found

theorem viewAbsent {t : Ty} {sort conv : String} {c s v : T}
    (conversion : conv = "prim_bool" ∨ conv = "prim_number")
    (ready : ViewReady t sort c s v)
    (test : ∀ u : Slot sort, op {} "value_viewable_as" [c,s,v,u.val] ≠ yes) :
    ∀ a : E t, op {} "value_viewable_as" [c,s,v,op {} conv [a.val]] ≠ yes := by
  intro a
  cases h : a.val.ok with
  | false =>
    have bad : op {} conv [a.val] = .fault conv := by
      simp [op,h]
    rw [bad]
    have fail : op {} "value_viewable_as" [c,s,v,.fault conv] =
        .fault "value_viewable_as" := by simp [op,T.ok]
    rw [fail]
    exact nofun
  | true =>
    have good : op {} conv [a.val] = asVal a.val := by
      rcases conversion with rfl|rfl <;> simp only [op,h,List.all_cons,List.all_nil] <;> rfl
    rw [good]
    exact visibleAbsent test (ready _ a.property h)

end JsProof.JSCert.Restore

#print axioms JsProof.JSCert.Restore.plain
#print axioms JsProof.JSCert.Restore.abnormalResult
#print axioms JsProof.JSCert.Restore.parseIff
#print axioms JsProof.JSCert.Restore.parseFailure
#print axioms JsProof.JSCert.Restore.visibleAbsent
#print axioms JsProof.JSCert.Restore.viewAbsent
