import Test262AssignmentGlobalRead

/-!
Create an own data property for an absent global, or replace the
pre-existing writable eval binding. Prove both transitions against the
ordinary assignment machine.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AssignmentGlobal
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State)
open AssignmentVariable (global initial scope ctx binding)
open Objects.Compound.Env (Record Resolves resolve_iff)
open CompoundAccess (constant require_eq)
open JsProof.Test262.Runtime (Lexeme)

def native : Descriptor := .data (.object CompoundEnv.initial.nodes.length) true false true

def Program.write (h : World) (p : Program) : Option World := do
  let obj ← h.node global
  if p.name == "eval" then
    guard (decide (obj.own (key p.name) = some native))
  else
    guard obj.extensible
    guard (decide (obj.own (key p.name) = none))
    let .none ← search h global (key p.name) h.nodes.length | none
  return h.setNode global (obj.put (key p.name) p.slot)

def Program.Written (h t : World) (p : Program) : Prop :=
  ∃ o, h.node global = some o ∧
    (if p.name == "eval" then o.own (key p.name) = some native
     else o.extensible = true ∧ o.own (key p.name) = none ∧
       Search h global (key p.name) h.nodes.length none) ∧
    t = h.setNode global (o.put (key p.name) p.slot)

variable {p : Program} {h t : World}

theorem write_iff : p.write h = some t ↔ p.Written h t := by
  unfold Program.write Program.Written
  constructor
  · intro ok
    obtain ⟨o,node,ok⟩ := unpack ok
    refine ⟨o,node,?_⟩
    cases kind : p.name == "eval" with
    | true =>
      rw [kind] at ok
      obtain ⟨_,hit,done⟩ := unpack ok
      cases done
      have checked : o.own (key p.name) = some native := of_decide_eq_true (guarded hit)
      exact ⟨checked,rfl⟩
    | false =>
      rw [kind] at ok
      obtain ⟨_,ext,ok⟩ := unpack ok
      obtain ⟨_,empty,ok⟩ := unpack ok
      obtain ⟨hit,gone,done⟩ := unpack ok
      cases hit <;> cases done
      exact ⟨⟨guarded ext,of_decide_eq_true (guarded empty),search_iff.mpr gone⟩,rfl⟩
  · rintro ⟨o,node,check,rfl⟩
    refine repack node ?_
    cases kind : p.name == "eval" <;> rw [kind] at check
    · obtain ⟨ext,empty,gone⟩ := check
      refine repack (x := ()) ?_ (repack (require_eq empty) (repack gone.run rfl))
      rw [ext];rfl
    · change o.own (key p.name) = some native at check
      exact repack (require_eq check) rfl

theorem Program.Written.own (ok : p.Written h t) :
    ∃ o, t.node global = some o ∧ o.own (key p.name) = some p.slot := by
  obtain ⟨_,node,_,rfl⟩ := ok
  exact ⟨_,Heap.node_setNode node _,Object.own_put ..⟩

theorem Program.Written.executed (ok : p.Written h t) :
    Objects.Assignment.Executes p.action h (.normal p.value,t) := by
  obtain ⟨o,node,check,rfl⟩ := ok
  unfold Program.slot
  cases kind : p.name == "eval" <;> rw [kind] at check
  · obtain ⟨ext,empty,gone⟩ := check
    have missing : Resolves (ctx false p.name) h scope (.normal none,h) := by
      apply Resolves.next (t := h)
      · rw [Objects.Compound.Env.has,show Key.string (ctx false p.name).name = key p.name from rfl,
          gone.run];rfl
      · exact .absent
    apply Objects.Assignment.run_iff.mp
    exact Objects.Assignment.Env.implicit_global missing rfl rfl
      ⟨none,gone,.absent (.create node empty ext)⟩
  · have length : h.nodes.length ≠ 0 := by
      intro empty
      cases nodes : h.nodes with
      | nil =>
        unfold Heap.node at node
        rw [nodes] at node;cases node
      | cons => rw [nodes] at empty; cases empty
    have hit : Search h global (key p.name) h.nodes.length (some ⟨global,native⟩) := by
      cases num : h.nodes.length with
      | zero => exact False.elim (length num)
      | succ => exact .own node check
    have found : Resolves (ctx false p.name) h scope (.normal (some (.object global false)),h) := by
      apply Resolves.found
      rw [Objects.Compound.Env.has,show Key.string (ctx false p.name).name = key p.name from rfl,
        hit.run]; rfl
    refine (Objects.Assignment.Env.fixed found).mpr ⟨h,rfl,?_⟩
    have replace : Set (ctx false p.name).calls h global (key p.name) p.value (.object global)
        h.nodes.length (.normal true,h.setNode global (o.put (key p.name)
          (.data p.value true false true))) :=
      ⟨_,hit,.data (.replace node check)⟩
    change Objects.Compound.Env.putBinding (ctx false p.name) h global p.value = _
    rw [Objects.Compound.Env.putBinding,show Key.string (ctx false p.name).name = key p.name from rfl,
      hit.run,set_iff.mp replace];rfl
end JsProof.Test262.AssignmentGlobal
