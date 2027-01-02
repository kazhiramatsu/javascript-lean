import FlowClassStringCustomDeclare

/-! Each field allocates its own function and prototype, then executes a data definition or an inherited assignment, then registers the method identity. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringCustom.CustomFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine insist expectTrue Confirms)
open StringScripts (World State getter proto)
open StringScripts.StringFlow (V fire fires)
open StringOverride (Declared declare)
open StringOverride.OverrideFlow (allocate allocate_iff)
open StringFactory (keys)

open Strings.Member (Mode Wrote)

def field (mode : Mode) (i : ObjectId) (m : Member) (c : Option Candidate) : Task Unit :=
  (issue c).bind fun ids =>
  (heap.embed (Flow.MemberWrite.put fire i m.key (.object ids.1) mode)).bind fun _ =>
    .read fun f => .write ⟨f.heap,(ids.1,m.code) :: f.methods⟩ (.done ())

theorem field_iff {mode i m c f g} :
    Runs machine (field mode i m c) f () g ↔
    ∃ fn p t u, Runs machine (choose c) f.heap (fn,p) t ∧
      Wrote getter t i m.key (.object fn) mode u ∧ g = ⟨u,(fn,m.code) :: f.methods⟩ := by
  rw [field,Runs.bind_iff]
  constructor
  · rintro ⟨⟨fn,p⟩,_,first,next⟩
    obtain ⟨t,alloc,rfl⟩ := issue_iff.mp first
    obtain ⟨_,_,write,bind⟩ := Runs.bind_iff.mp next
    obtain ⟨u,step,rfl⟩ := heap.frame.mp write
    rw [Runs.read_iff,Runs.write_iff] at bind
    cases bind
    exact ⟨fn,p,t,u,alloc,(Flow.MemberWrite.put_iff fires).mp step,rfl⟩
  rintro ⟨fn,p,t,u,alloc,write,rfl⟩
  exact ⟨(fn,p),_,issue_iff.mpr ⟨t,alloc,rfl⟩,
    .bind (heap.frame.mpr ⟨u,(Flow.MemberWrite.put_iff fires).mpr write,rfl⟩) (.read (.write .done))⟩

def members (mode : Mode) (i : ObjectId) : List Member → List Candidate → Task Unit
  | [],_ => .done ()
  | x :: rest,cs => (field mode i x cs.head?).bind fun _ => members mode i rest cs.tail

end JsProof.Test262.StringCustom.CustomFlow
