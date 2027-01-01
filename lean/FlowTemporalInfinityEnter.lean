import FlowTemporalInfinityArgument
import FlowTemporalInvalidMember
import FlowTemporalPath

/-!
Resolve the built-in in the sampled world. Prototype methods additionally
resolve on the actual receiver. The argument preparation and receiver
check are separate operations with the argument address threaded through.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalInfinityComposition
open Objects Objects.Temporal TemporalInfinity
open TemporalInvalid (Site Live Ready)
open TemporalTypes (Part Bag)
open GeneratorMeta (V key ascii)
open Values (Text Number)
open NumberHook (Hook Log)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {r : TemporalInvalid.Realm} {sym : SymbolId}
  {w t u z y d : World S} {i j b : ObjectId} {k : Part} {v : V}
  {more : List V} {a : Trial} {opt : Option Text} {p : TemporalInfinity.Program}
  {sign : Sign} {strict monitor : Bool}

open TemporalInvalidComposition (test_step member member_step gate_iff)
open TemporalWorld (path path_step)

def resolve (strict : Bool) (r : TemporalInvalid.Realm) (p : TemporalInfinity.Program)
    (i : ObjectId) : Code S Unit :=
  seq (path strict {} r.root r.fn p.site.target) <|
  seq (ensure (r.calls r.fn)) <|
    if p.site.op.proto then member r p.site i else .done ()

theorem resolve_step {A : Type} {code : Code S A} {out : A} :
    Runs sys (seq (resolve strict r p i) code) w out t ↔
      TemporalBuiltin.Resolved strict w.heap r.root r.fn p.site.target ∧ r.calls r.fn = true ∧
      (p.site.op.proto = true → TemporalInvalid.MemberLookup r p.site w i) ∧
      Runs sys code w out t := by
  rw [seq_iff]
  constructor
  · rintro ⟨_,first,next⟩
    rw [resolve,path_step,test_step] at first
    obtain ⟨found,callable,member⟩ := first
    refine ⟨found,callable,?_⟩
    by_cases proto : p.site.op.proto = true
    · rw [ite_eq_left proto] at member
      obtain ⟨got,ran⟩ := member_step.mp (seq_iff.mpr ⟨_,member,next⟩)
      exact ⟨fun _ => got,ran⟩
    · rw [ite_eq_right proto] at member
      cases member
      exact ⟨fun h => False.elim (proto h),next⟩
  · rintro ⟨found,callable,got,ran⟩
    refine ⟨w,?_,ran⟩
    rw [resolve,path_step,test_step]
    refine ⟨found,callable,?_⟩
    split
    · next proto =>
      have sub : Runs sys (seq (member r p.site i) (.done ())) w () w :=
        member_step.mpr ⟨got proto,.done⟩
      obtain ⟨_,h,done⟩ := seq_iff.mp sub
      cases done; exact h
    · exact .done

def enter (p : TemporalInfinity.Program) (i b : ObjectId) (a : Trial) (more : List V) : Code S Unit :=
  if p.site.op.proto then TemporalInvalidComposition.gate p.site i (arguments p i b a more)
  else .done ()

theorem enter_iff : Runs sys (enter p i b a more) z () t ↔
    (p.site.op.proto = true → TemporalInvalid.Enters p.site z i (arguments p i b a more)) ∧ z = t := by
  rw [enter]
  split
  · next proto =>
    rw [gate_iff]
    exact and_congr_left' ⟨fun h _ => h,fun h => h proto⟩
  · next no =>
    exact ⟨(fun h => by cases h; exact ⟨fun eq => False.elim (no eq),rfl⟩),
      fun ⟨_,eq⟩ => by cases eq; exact .done⟩

end JsProof.Test262.TemporalInfinityComposition
