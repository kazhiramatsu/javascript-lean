import Test262TemporalDisplayTableCells

/-!
Bind the destructured values and the result of each call to its
lexical name. A comparison receives the actual returned text. The
same object address is used for all calls in one iteration.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDisplayTable
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)
open TemporalInvalid (Realm Site Live text)
open TemporalPrecision (Entries Bag Pristine)
open TemporalStringPrecision (Saved Bound site)
open TemporalFractionalDigits (Address Known Names Query Observed)
open TemporalTypes (Available)
open TemporalLex (Reader take word string endTest)
open TemporalFractionalDigits (addName initial Created)

def BoundResult (strict : Bool) (c : Call) :=
  match c.dest,c.expected with
  | none,_ => True
  | some name,some s => Bound strict name (text s)
  | some _,none => False

inductive Steps (strict : Bool) (r : Realm) (fn : ObjectId) (v : Payload) (i : ObjectId) :
    World S → List Call → World S → Prop where
  | done {w} : Steps strict r fn v i w [] w
  | more {w b u t : World S} {j rest} {c : Call} :
      Observed r fn w v i c.query j b u → BoundResult strict c →
      Steps strict r fn v i u rest t → Steps strict r fn v i w (c::rest) t

variable {S : Type} {r : Realm} {w u t : World S} {f : Family} {strict : Bool}
  {fn i j a : ObjectId} {d : Address} {ns out : Names} {v : Payload} {x : Row} {m : Mode}

def Writable (c : Call) := ∀ name, c.dest = some name → ∃ s, c.expected = some s

theorem writes {cs} (plan : calls m x = some cs) : ∀ c ∈ cs, Writable c := by
  obtain ⟨a,s,x⟩ := x
  cases m <;> cases a <;> cases x <;> cases plan
  all_goals
    intro c mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    first
    | exact mem.symm ▸ (by intro name h; exact ⟨_,rfl⟩)
    | (rcases mem with rfl | rfl | rfl)
    | (rcases mem with rfl | rfl)
  all_goals
    unfold Writable
    intro name hit
    first | exact ⟨_,rfl⟩ | cases hit

theorem steps {cs : List Call} (live : Live r (site v.family) w) (clean : Pristine r fn w)
    (saved : Saved r w v i) (can : ∀ c ∈ cs, Writable c)
    (ok : cs.all (Call.test v) = true) :
    ∃ t, Steps strict r fn v i w cs t ∧ w.extendsHeap t := by
  induction cs generalizing w with
  | nil => exact ⟨_,.done,World.unchanged _⟩
  | cons c cs ih =>
    rw [List.all_cons] at ok
    obtain ⟨one,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨j,b,u,observed,ext⟩ := TemporalFractionalDigits.invoke live clean saved (q := c.query) one
    have dest : BoundResult strict c := by
      unfold BoundResult
      cases h : c.dest with
      | none => exact True.intro
      | some name =>
        obtain ⟨s,same⟩ := can c (.head _) name h
        rw [same]
        exact TemporalStringPrecision.bound _ _ _
    obtain ⟨t,tail,more⟩ := ih (live.preserved ext) (clean.more ext)
      observed.receiver (fun y hy => can y (.tail _ hy)) rest
    exact ⟨_,.more observed dest tail,World.append ext more⟩

def NamesBound (strict : Bool) (name : String) (c : Cell) :=
  let first := match c.row.arg with | .unit _ k => text k | _ => Value.object c.receiver
  Bound strict name first ∧
  match c.row.full with
  | none => Bound strict "expected" (text c.row.expected)
  | some full => Bound strict "unbalancedAuto" (text c.row.expected) ∧
      Bound strict "unbalancedFull" (text full)

theorem names (strict : Bool) (name : String) (c : Cell) : NamesBound strict name c := by
  refine ⟨TemporalStringPrecision.bound _ _ _,?_⟩
  split
  · exact TemporalStringPrecision.bound _ _ _
  · exact ⟨TemporalStringPrecision.bound _ _ _,TemporalStringPrecision.bound _ _ _⟩

end JsProof.Test262.TemporalDisplayTable
