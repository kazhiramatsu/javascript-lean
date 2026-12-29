import Test262ArgumentDetach
import ObjectContract

/-!
A contract for a list of checked descriptor statements uses the entire
live Frame. In particular it keeps the object identity and parameter
map across the boundary. A failed assertion or unsupported statement
has no result in this executor. It cannot prove a contract by vacuity.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ArgumentScripts
open Objects DescriptorScripts

variable {strict helper : Bool} {m t final : Frame} {xs ys : List Statement}

theorem Steps.append (left : Steps strict helper m xs t) (right : Steps strict helper t ys final) :
    Steps strict helper m (xs ++ ys) final := by
  induction left with
  | done => exact right
  | next one _ ih => exact .next one (ih right)

theorem Steps.split (run : Steps strict helper m (xs ++ ys) final) :
    ∃ u, Steps strict helper m xs u ∧ Steps strict helper u ys final := by
  induction xs generalizing m with
  | nil => exact ⟨m,.done _,run⟩
  | cons a rest ih =>
    cases run with
    | next one more =>
      obtain ⟨u,left,right⟩ := ih more
      exact ⟨u,.next one left,right⟩

theorem Steps.live_at_end {l : Link} (run : Steps strict helper m xs t)
    (nonempty : xs ≠ []) (live : l ∈ t.links) :
    ∃ o, t.heap.node t.id = some o ∧ WritableAt o l.key := by
  induction run with
  | done => exact False.elim (nonempty rfl)
  | @next m n t a rest one more ih =>
    cases rest with
    | nil => cases more; exact one.writable_at live
    | cons => exact ih (by intro h; cases h) live

theorem Steps.retained {l : Link} (run : Steps strict helper m xs t)
    (live : l ∈ t.links) : l ∈ m.links := by
  induction run with
  | done => exact live
  | next one _ ih => exact one.no_new_links (ih live)

def segment (strict helper : Bool) (xs : List Statement) : Logic.Action Frame Unit := fun m =>
  match execute strict helper m xs with
  | none => none
  | some t => some (.normal (),t)

theorem segment_iff {c} : segment strict helper xs m = some (c,t) ↔
    c = .normal () ∧ Steps strict helper m xs t := by
  constructor
  · intro h
    unfold segment at h
    cases e : execute strict helper m xs with
    | none => rw [e] at h; cases h
    | some f => rw [e] at h; cases h; exact ⟨rfl,execute_iff.mp e⟩
  · rintro ⟨rfl,run⟩
    rw [segment,execute_iff.mpr run]

theorem segment_append :
    segment strict helper (xs ++ ys) m =
      Logic.bind (segment strict helper xs) (fun _ => segment strict helper ys) m := by
  cases h : execute strict helper m xs with
  | none =>
    have absent : execute strict helper m (xs ++ ys) = none := by
      cases e : execute strict helper m (xs ++ ys) with
      | none => rfl
      | some u =>
        obtain ⟨_,left,_⟩ := (execute_iff.mp e).split
        rw [execute_iff.mpr left] at h
        cases h
    rw [Logic.bind,segment,segment,absent,h]
  | some mid =>
    have left := execute_iff.mp h
    have eq : execute strict helper m (xs ++ ys) = execute strict helper mid ys := by
      cases e : execute strict helper m (xs ++ ys) with
      | none =>
        cases g : execute strict helper mid ys with
        | none => rfl
        | some u =>
          rw [execute_iff.mpr (left.append (execute_iff.mp g))] at e
          cases e
      | some u =>
        obtain ⟨v,first,last⟩ := (execute_iff.mp e).split
        cases left.unique first
        exact (execute_iff.mpr last).symm
    rw [Logic.bind,segment,segment,eq,h]
    rfl

theorem segment_contract {p i : Frame → Prop} {q : Logic.Post Frame Unit}
    (left : Logic.Triple p (segment strict helper xs) (fun a v => a = .normal () ∧ i v))
    (right : Logic.Triple i (segment strict helper ys) q) :
    Logic.Triple p (segment strict helper (xs ++ ys)) q := by
  intro u pre
  obtain ⟨a,v,first,rfl,mid⟩ := left u pre
  obtain ⟨b,w,last,ok⟩ := right v mid
  refine ⟨b,w,?_,ok⟩
  rw [segment_append,Logic.bind,first]
  exact last

theorem segment_preserves (l : Link) :
    Logic.Preserves (segment strict helper xs) (fun v => l ∉ v.links) := by
  intro u a v absent done
  exact (segment_iff.mp done).2.no_relink absent

/-- Every split point in a successful source has a unique frame.
A link present at exit survived each preceding statement, with a
writable data property at every nonempty prefix. -/
def Cuts (strict helper : Bool) (p : Program) (start finish : Frame) :=
  ∀ xs ys, p.body = xs ++ ys →
    ∃ mid, Steps strict helper start xs mid ∧ Steps strict helper mid ys finish ∧
      (∀ other, Steps strict helper start xs other → mid = other) ∧ mid.id = start.id ∧
      ∀ l, l ∈ finish.links → l ∈ mid.links ∧
        (xs ≠ [] → ∃ o, mid.heap.node mid.id = some o ∧ WritableAt o l.key)

theorem Steps.cuts {p : Program} (run : Steps strict helper m p.body final) :
    Cuts strict helper p m final := by
  intro before after eq
  rw [eq] at run
  obtain ⟨u,left,right⟩ := run.split
  refine ⟨u,left,right,fun _ other => left.unique other,left.identity,?_⟩
  intro l live
  have survived := right.retained live
  exact ⟨survived,fun ne => left.live_at_end ne survived⟩

def Segmented (helper strict : Bool) (effective : String) :=
  ∃ ts p first last, LexedWith SearchScripts.lexAll strict effective ts ∧
    parseProgram ts = some p ∧ admissible p = true ∧ Entered strict p first ∧
    Steps strict helper first p.body last ∧ Cuts strict helper p first last

theorem Pass.segmented {effective : String} (proof : Pass helper strict effective) :
    Segmented helper strict effective := by
  obtain ⟨ts,p,lex,parsed,safe,last,first,entry,steps⟩ := proof
  exact ⟨ts,p,first,last,lex,parsed,safe,entry,steps,steps.cuts⟩

theorem segmented_iff {effective : String} :
    Segmented helper strict effective ↔ Pass helper strict effective := by
  constructor
  · rintro ⟨ts,p,first,last,lex,parsed,safe,entry,steps,_⟩
    exact ⟨ts,p,lex,parsed,safe,last,first,entry,steps⟩
  · exact Pass.segmented

end JsProof.Test262.ArgumentScripts
