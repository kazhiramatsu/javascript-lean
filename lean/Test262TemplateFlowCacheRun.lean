import Test262TemplateFlowCache

/-!
An intervening call at a distinct site advances the cache but leaves the numeric substitution counter unchanged. Every comparison reads the actual captured array.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemplateFlow
open GeneratorMeta (V num key ascii str unpack repack)
open Objects (Heap Key Outcome Object ObjectId Descriptor)
open Values (Datum Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take textToken numberToken)
open FunctionNew.Read (Reader)
open TemplateValues (Segment Literal)
open Objects
open AnnexProperty (allowed permit)
open ArrowBindings (Store)
open TemplateValues.Template (Site State Entry Request Live request request_iff base)
open TemplateValues.Template (Parts)
open TemplateCache (advance identity Advance Coherent)
open TemplateCache.Invoke (closure allocated)
open TemplateCache (assign global Apart)
open ArrowBindings (property property_observed)

open FunctionReturn (fetch initializeNames)
open Objects.Assign (indexKey lengthKey)
open TemplateTags (assign_read)

namespace Cache

structure Probe where
  index : Nat
  same : Bool
  deriving Lean.ToExpr

structure Program where
  begin : Nat
  named : Parts
  direct : Parts
  operand : Nat
  tests : List Probe
  deriving Lean.ToExpr

def named (p : Program) : Source Operand := ⟨⟨0,0,0⟩,p.named,.post⟩
def direct (p : Program) : Source Operand := ⟨⟨0,0,1⟩,p.direct,.constant p.operand⟩
def stream (p : Program) := [named p,named p,direct p,named p,named p]

def observe (f : Frame) (q : Probe) : Option Unit := do
  let .object observed ← property f.world.heap (.object list.1) (indexKey q.index) | none
  let .object expected ← global f.vars "expect" | none
  guard (decide (observed = expected) = q.same)

def Passed (f : Frame) (q : Probe) :=
  ∃ i j, Get FunctionNew.deny f.world.heap list.1 (indexKey q.index) (.object list.1)
    f.world.heap.nodes.length (.normal (.object i),f.world.heap) ∧
    global f.vars "expect" = some (.object j) ∧ decide (i = j) = q.same

theorem observe_iff : observe f q = some () ↔ Passed f q := by
  constructor
  · intro ok
    obtain ⟨a,left,ok⟩ := unpack ok
    cases a with
    | object i =>
      obtain ⟨b,right,ok⟩ := unpack ok
      cases b with
      | object j => exact ⟨i,j,property_observed left,right,allowed ok⟩
      | _ => cases ok
    | _ => cases ok
  · rintro ⟨i,j,left,right,same⟩
    exact repack (ArrowBindings.property_iff.mpr ⟨_,left⟩) (repack right (permit same))

def tests (f : Frame) : List Probe → Option Unit
  | [] => some ()
  | q::qs => do
    observe f q
    tests f qs

theorem tests_iff :
    tests f qs = some () ↔ ∀ q ∈ qs, Passed f q := by
  induction qs with
  | nil => exact ⟨fun _ _ h => (nomatch h),fun _ => rfl⟩
  | cons x xs ih =>
    constructor
    · intro ok
      obtain ⟨⟨⟩,first,tail⟩ := unpack ok
      intro q h
      cases h with
      | head => exact observe_iff.mp first
      | tail _ mem => exact ih.mp tail _ mem
    · intro ok
      exact repack (observe_iff.mpr (ok _ (.head _))) (ih.mpr (fun _ mem => ok _ (.tail _ mem)))

def execute (p : Program) : Option Unit := do
  let f ← init p.begin
  let (_,z) ← run machine (stream p) f
  tests z p.tests

def Effects (p : Program) :=
  ∃ f ids z, init p.begin = some f ∧ Trace machine (stream p) f ids z ∧
    ∀ q ∈ p.tests, Passed z q

theorem execute_iff : execute p = some () ↔ Effects p := by
  constructor
  · intro ok
    obtain ⟨f,setup,ok⟩ := unpack ok
    obtain ⟨⟨ids,z⟩,steps,ok⟩ := unpack ok
    exact ⟨_,_,_,setup,(run_iff (init_state setup).1).mp steps,tests_iff.mp ok⟩
  · rintro ⟨f,ids,z,setup,calls,ok⟩
    exact repack setup (repack ((run_iff (init_state setup).1).mpr calls) (tests_iff.mpr ok))

def posts : List (Source Operand) → Nat
  | [] => 0
  | a::xs => match a.action with
    | .post => posts xs + 1
    | .constant _ => posts xs

theorem advanced (calls : Trace machine xs f ids z) :
    z.cursor = f.cursor + posts xs := by
  induction calls with
  | nil => rfl
  | @cons x f i u t xs ids z one _ ih =>
    have body : Visited x.action f u i t := one.effects
    rw [ih,body.post,posts]
    cases x.action with
    | post =>
      change f.cursor+1+posts xs = f.cursor+(posts xs+1)
      rw [Nat.add_assoc,Nat.add_comm 1]
    | constant => rfl

theorem completed (ok : Effects p) :
    ∃ z, z.cursor = p.begin + 4 ∧ ∀ q ∈ p.tests, Passed z q := by
  obtain ⟨_,_,z,ready,calls,seen⟩ := ok
  have cursor := advanced calls
  rw [(init_state ready).2.1] at cursor
  exact ⟨z,cursor,seen⟩

end Cache

end JsProof.Test262.TemplateFlow
